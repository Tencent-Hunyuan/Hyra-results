# 效率与精度：INT8 解码器 + 零回归 SiteHead-v1.5

本文记录两个推理侧优化的**实现方式、可复现的测量值，以及它们各自的适用边界**。所有数字都来自
H20（`NVIDIA H20`，torch 2.7.1，triton 3.3.1）上的实测，机器可读原始汇总在
`docs/measurements/h20_efficiency.json`。

先说结论，也先说清边界：

| 优化 | 真实收益 | 代价 / 边界 |
|---|---|---|
| 内嵌精简推理引擎 + 6 项零损优化（`hydenovo._runtime`） | **零外部 `RFD4-Proteina` 仓库依赖**；冷加载 **16.66 s → 3.32 s（5.03×）**；端到端 60 步生成 `compile=True` 提速 **2.04×–2.37×**（`L=800` 123.38 → 52.15 s/design） | 数值等价（FP32 42 层最大差 `2.86e-6`，Bio-VA-VAE 解码 `0.0`，BF16 单步误差 ≤1 ULP）；首次 `compile=True` 需约 4–14 s/shape 预热 |
| INT8 W8A8 解码器 | 解码器权重显存 **488.90 → 124.54 MiB（-74.5%）**；相对原伪量化路径提速 **2.62×–5.79×** | 相对**编译后**的 BF16 仍慢 1.17×–1.64×；坐标与 BF16 相差 0.0035–0.0116 Å |
| SiteHead-v1.5 侧分支 | Apo Macro AUROC **0.5477 → 0.8275**；Decoy 误报 **0.9208 → 0.5112**（理想 0.50） | 生成主干 **bit-exact 零改动**（实测最大差 `0.0`），但需要额外 57 MB 侧分支权重 |

---

## 1. INT8 W8A8 解码器（`hydenovo.fast_int8`）

### 1.1 问题

Stage-3b 用 INT8 W8A8 量化感知训练打磨了解码器，但发布的**推理**路径仍然执行
`fake_quant_int_sr(..., use_sr=False)` 的 eager FP32 伪量化，再走 BF16 `nn.Linear`。
伪量化每次前向都要重建一份 FP32 权重副本，并对激活做一遍 FP32 逐元素运算，结果是量化后的解码器
**比朴素 BF16 更慢**（H20 实测减速 1.78×–2.59×）。

### 1.2 做法

用 QAT 真正训练出来的那套算术替换掉它：

1. **离线**把权重打包成 INT8 `[N, K]`（contiguous，所以 `.t()` 直接就是 `torch._int_mm` 要的
   列主序 `[K, N]`，不需要额外拷贝）+ FP32 逐输出通道 scale；
2. 单趟 Triton 动态逐行对称 INT8 激活量化；
3. `torch._int_mm` 走原生 INT8 Tensor Core；
4. 单趟 Triton INT32 → BF16/FP16/FP32 反量化 + bias 尾声，**不产生 FP32 `[M, N]` 临时张量**。

量化数学与 `fake_quant_int_sr(..., use_sr=False)` 严格一致：对称、`Qmax=127`、
round-to-nearest-even、权重逐输出通道、激活逐行动态。**变化的是舍入发生的位置**：参考路径把值
舍入到 INT8 后立刻缩放回 BF16 再做一次 BF16 矩阵乘，本路径把整数保留到 INT32 精确累加。

### 1.3 精度

相对 BF16 参考，`L=100..1000` 全长：

| 长度 | 重原子坐标 RMSD vs 伪量化 (Å) | vs BF16 (Å) | 序列一致率 |
|---:|---:|---:|---:|
| 100 | 0.00381 | 0.00351 | 100.00% |
| 200 | 0.00389 | 0.00361 | 100.00% |
| 400 | 0.01163 | 0.01149 | 100.00% |
| 600 | 0.00472 | 0.00471 | 100.00% |
| 800 | 0.00577 | 0.00529 | 100.00% |
| 1000 | 0.00591 | 0.00561 | 100.00% |

**为什么这算"无精度损失"**：偏差量级（≤0.012 Å）远低于 QAT 本身引入的量化误差，且低于
Bio-VA-VAE 重建误差（0.107 Å 重原子 RMSD）一个数量级以上；序列恢复率 100% 保持不变。
INT32 精确累加对 QAT 目标的忠实度**不低于**它所替换的伪量化路径——伪量化路径在 BF16 矩阵乘时
还会额外引入一次 BF16 累加误差。

这是本仓库能给出的最诚实的表述：**相对它所替换的伪量化参考路径，数值等价且更忠实；
相对纯 BF16 存在 ≤0.012 Å 的、由 INT8 量化本身决定的偏差。**

### 1.4 延迟（H20）

| 长度 (batch) | BF16 eager | 伪量化 W8A8 | Fast INT8 | Fast INT8 `compile` | BF16 `compile` | Fast `compile` / BF16 eager | Fast `compile` vs 伪量化 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 (4) | 13.22 ms | 33.48 ms | 21.31 ms | **8.61 ms** | 5.27 ms | 0.65× | **3.89×** |
| 200 (4) | 13.77 ms | 35.34 ms | 21.67 ms | **6.10 ms** | 5.21 ms | 0.44× | **5.79×** |
| 400 (4) | 13.96 ms | 36.19 ms | 21.88 ms | **9.66 ms** | 7.47 ms | 0.69× | **3.75×** |
| 600 (4) | 18.52 ms | 35.73 ms | 21.98 ms | **12.78 ms** | 10.39 ms | 0.69× | **2.80×** |
| 800 (2) | 14.42 ms | 35.63 ms | 21.84 ms | **10.49 ms** | 8.07 ms | 0.73× | **3.40×** |
| 1000 (2) | 18.85 ms | 33.61 ms | 21.24 ms | **12.84 ms** | 10.59 ms | 0.68× | **2.62×** |

**诚实解读**：`Fast INT8 + compile` 把伪量化路径的 1.78×–2.59× 减速翻转为 BF16 eager 的
0.44×–0.73×。但和同样编译过的 BF16 比仍是 1.17×–1.64× **更慢**——在 H20 上，动态逐行量化激活
kernel 的发射开销在中小矩阵规模下压过了 INT8 GEMM 的收益。所以：

- **要用它**：当解码器权重显存（-74.5%）是瓶颈，或 batch 足够大让 GEMM 工作量压过量化 kernel 开销时。
- **不要用它**：如果你的目标是纯粹的墙钟加速，`torch.compile` 后的 BF16 更快。这种情况下应当只用
  BF16 + `torch.compile`，不要开 INT8。

### 1.5 用法

```python
from hydenovo import HyDeNovoModel

model = HyDeNovoModel.from_pretrained("weights", device="cuda", ae_decoder_int8=True)
print(model.int8_stats)
# {'mode': 'fast_int8_w8a8_int_mm', 'replaced_linears': 136, 'skipped_linears': 4,
#  'replaced_params': 127598592, 'int8_bytes': ..., 'bf16_equivalent_bytes': ...}
```

替换的是 **136 个解码器 trunk 线性层（127.6 M 参数）**，与 QAT 的作用域完全一致：编码器、特征工厂
（`init_repr_factory` / `cond_factory` / `pair_rep_factory`）、32 维瓶颈、输出头
（`logit_linear` / `struct_linear` / `atom_presence_linear`）、norm 与教师头一律不动。
编码器必须保持不动——它定义了 flow 主干训练时对齐的潜空间。

在 CUDA 上跑微基准：

```bash
python -m hydenovo bench --shape 100x4 --shape 400x4 --shape 1000x2 --out bench.json
```

> 注意：`bench` 是**孤立 `nn.Linear` 微基准**，不是完整解码器。完整解码器的端到端数字见上表。

---

## 2. SiteHead-v1.5 侧分支（`hydenovo.sitehead`）

### 2.1 问题

发布的 1.0 位点头只用 holo（有配体）复合物训练，因此对无配体（apo）结构**过度敏感**：
在 170 个严格 post-2024 留出复合物上，Apo Macro AUROC 仅 0.5477，且在 92% 的非相互作用
decoy 上误报（理想值约 50%）。

### 2.2 做法

就地重训这个头会移动生成主干。所以这里**保持主干逐位不变**，只在 `predict_sites` 调用期间
换入位点头侧分支——`transformer_layers.12-13`、`pair_update_layers.12`、`site_head`，
约 28.5 M 参数 / 57 MB BF16——退出时恢复原张量。

### 2.3 结果（170 个严格 post-2024 复合物，`unf2_p050_d025_s0` 分支）

| 分支 | Holo Macro | Apo Macro | Apo PPI | Apo Ligand | Apo NA | Decoy True ↑ | Decoy 误报 ↓（理想 0.50） |
|---|---:|---:|---:|---:|---:|---:|---:|
| 发布基线 (1.0) | 0.9994 | 0.5477 | 0.4415 | 0.5135 | 0.6880 | 0.5306 | 0.9208 |
| **SiteHead-v1.5** | **0.9974** | **0.8275** | **0.9142** | **0.6423** | **0.9260** | **0.8059** | **0.5112** |

主干特征最大绝对差实测 **`0.0`**（见 `test_sitehead_swap_restores_trunk_bit_exactly` 与
`SiteHeadV15SideBranch.verify_bit_exact`）。

### 2.4 用法

```python
# 当 weights/sitehead_v15_unified.safetensors 存在时，from_pretrained 会自动加载；
# 也可显式传入 .safetensors 或 .pt 路径（传 site_head_path=False 可关闭自动加载）
model = HyDeNovoModel.from_pretrained("weights", device="cuda")
logits = model.predict_sites_v15(batch)      # [N_prot, 3]: ppi / ligand / nucleic

# 自检：确认侧分支对主干是 no-op
print(model.site_head.verify_bit_exact(model.proteina))   # {'max_abs_diff': 0.0, ...}
```

> `sitehead_v15_unified.safetensors` 为脱敏导出格式（无 pickle，80 个 BF16 张量），清单见
> `docs/CHECKPOINTS.md`。未加载侧分支时调用 `predict_sites_v15` 会明确报错，而不是静默退回旧头。

---

## 3. 内嵌独立推理引擎与 6 项零损优化（`hydenovo._runtime`）

### 3.1 零外部仓库依赖

原加载路径依赖完整 `RFD4-Proteina` 仓库及其训练/评估生态（`lightning`、`hydra`、`omegaconf`、
`atomworks`、`biotite`、`scipy`、`einops`、`jaxtyping`、`wandb`、`rich`）。现已将推理所需最小子集
内嵌为纯 PyTorch + NumPy 模块 `hydenovo/_runtime/`（BSD-3-Clause 许可归属见
`THIRD_PARTY_LICENSES/RFD4_PROTEINA_BSD3.txt`），安装仅需 `torch`、`safetensors`、`numpy`、`pyyaml`
四个常规依赖，完全兼容已发布的 `weights/{flow,bio_vavae,sitehead_v15_unified}.safetensors`。

### 3.2 六项数学等价（零损）优化

1. **Meta-device 冷加载**：`with torch.device("meta"):` 构建网络骨架 + `safetensors` 直载 `assign=True` +
   仅物化非持久查找表，消除 Lightning/Hydra 导入及 ~2 GB CPU 随机权重初始化，H20 冷加载从
   **16.66 s → 3.315 s（5.03×）**。
2. **推理投影权重预融合 + 无填充快路径**：`TriangleMultiplicativeUpdate` 预打包 4 路输入投影（消除每设计
   2,520 次动态 `torch.cat`）、`PairBiasAttention` 合并 `to_qkv + to_g` 为单次 GEMM（配合
   `SiteHeadV15SideBranch.activate()` 原地刷新缓冲，保证侧分支切换零陈旧）；对无 padding 批次跳过冗余的
   `pair_mask` 构造与数十次 `[B, N, N, C]` 乘 1 访存。
3. **零拷贝 `FusedBiGatedPairReadIn` 列池化**：用按 batch 跨步 `torch.bmm(c_w[bi], zn[bi].transpose(0, 1))`
   替代 `zn.transpose(1, 2).contiguous()`（消除 `L=800` 每设计 ~1.24 TB 的 pair 转置拷贝）。H20 实测单算子
   `B=4, L=400` **2.962 → 1.801 ms（1.65×）**、`B=2, L=800` **6.760 → 3.479 ms（1.94×）**，`max_diff = 0.0`。
4. **Cycle-0 零状态跳过 + Recycle 条件去重**：推理时 `cycle == 0` 跳过全零 `[B, N, N, 384]` 分配与零输入
   `RMSNorm + Linear` 投影；当 `recycle_remaining` 饱和值不变时复用 `c`。
5. **跨 60 步静态特征预计算 + 距离直方图查表**：利用 `FeatureFactory.linear_out` 无 bias 的线性可加性，
   将 9/10 `O(N²)` pair 特征与 18/21 seq 特征的线性投影在采样前一次性预计算，每步仅通过
   `F.embedding(bin_idx, W_dist.T)` 直接查表累加动态距离项（消除 59× `[B, N, N, 107]` 拼接与 one-hot 散射）。
   同时仅在末步计算 `insertion`/`sequence`/`function` 辅助头，并跳过 de novo 生成中无用的 AE 编码器调用。
6. **可用推理 `torch.compile`**：修复上游评估分支 `_shapes_reserved` 恒假导致编译失效的问题，通过
   `HyDeNovoModel.from_pretrained(..., compile=True)` 启用主干与解码器分块编译。

### 3.3 端到端 60 步 H20 实测（论文标准调度 `tail_steps=16, p=1.75`，180 次主干前向 + Bio-VA-VAE 解码）

| 形状 (`L, B`) | 原基线 (`rfproteina` eager) | 内嵌 Eager 优化 | 内嵌 `compile=True`（稳态） | `compile=True` 相对原基线 | 峰值显存 (`compile`) |
|---|---:|---:|---:|---:|---:|
| `L=100, B=4` | 2.176 s/des | 2.048 s/des (1.06×) | **0.958 s/des** | **2.27×** | 2.20 GiB |
| `L=150, B=4` | 4.360 s/des | 3.472 s/des (1.26×) | **2.109 s/des** | **2.07×** | 2.65 GiB |
| `L=200, B=4` | 6.989 s/des | 5.660 s/des (1.23×) | **3.358 s/des** | **2.08×** | 3.37 GiB |
| `L=400, B=4` | 25.909 s/des | 21.662 s/des (1.20×) | **12.729 s/des** | **2.04×** | 8.18 GiB |
| `L=800, B=2` | 123.378 s/des | 107.897 s/des (1.14×) | **52.149 s/des** | **2.37×** | 14.60 GiB |

等价性与生成质量验证（H20）：
- 权重逐张量 `torch.equal`：**1,290 / 1,290**（Flow 591 + Bio-VA-VAE 699）与 SiteHead-v1.5 80 张量全部一致；
- FP32 数值等价：Flow 42 层（3 recycles × 14 层）开启全部优化后最大差 **`2.86e-6`**，Bio-VA-VAE 解码最大差 **`0.0`**；
- 独立 `generate_monomer(length=150, num_samples=4)` + 纯 Python `write_mmcif` 生成的 4 条 `L=150` 单体经
  Boltz-2（单序列 3 recycles）重折叠：**4/4 通过**，`scRMSD = 0.241 / 0.297 / 0.363 / 0.314 Å`，
  `scTM = 0.994–0.997`，`pLDDT = 94.0–95.6`。

### 3.4 独立运行示例

```bash
# 直接命令行生成（零外部仓库依赖）
python -m hydenovo generate --length 150 --num-samples 4 --weights weights --out designs/ --compile
```

```python
from hydenovo import HyDeNovoModel

model = HyDeNovoModel.from_pretrained("weights", device="cuda", compile=True)
designs = model.generate_monomer(length=150, num_samples=4, seed=42, output_dir="designs")
```

---

## 4. 复现

```bash
# 单元测试（无需 GPU；CUDA/Triton 相关用例会自动跳过）
pytest tests -q

# INT8 微基准（需 H20 或其它 Hopper/Ampere 卡）
python -m hydenovo bench --out bench.json
```

原始测量汇总：`docs/measurements/h20_efficiency.json`（含全部延迟、RMSD、AUROC 与权重显存数字）。
