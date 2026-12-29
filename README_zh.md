<div align="center">

# Hyra：混元研究智能体

**腾讯混元自主科研智能体的研究成果、模型与工具**

[![Hyra](https://img.shields.io/badge/Blog-Hyra-0052D9?style=flat-square)](https://hy.tencent.com/research/hyra)
[![Hyra 2.0](https://img.shields.io/badge/Blog-Hyra_2.0-0052D9?style=flat-square)](https://hy.tencent.ai/research/hyra2)
[![License](https://img.shields.io/badge/License-Apache_2.0-green?style=flat-square)](LICENSE)
[![Stars](https://img.shields.io/github/stars/Tencent-Hunyuan/Hyra-results?style=flat-square&logo=github)](https://github.com/Tencent-Hunyuan/Hyra-results)

[English](README.md) | **简体中文**

</div>

**Hyra**（**H**un**y**uan **R**esearch **A**gent）是腾讯混元研发的自主科研智能体。
第一版直接攻关数学、科学和 AI 工程中的开放问题；**Hyra 2.0** 更进一步，
沉淀可复用的科学工具、基础模型和研究工作流，让每一次研究都能为后续研究所用。

本仓库是两个版本的官方配套仓库。每项成果都附有可独立核验的产物：
解文件、论文、证书，或开源权重加推理代码和技术报告。

## 动态

- **2026-12-28** · [FFDist](AI4Science/ffdist/)：[hyqec](AI4Science/hyqec/) 的进阶升级版，将静态稳定子码、多轮噪声量子电路与经典 LDPC 码统一到单一二元矩阵框架，并配备 7 个经 Lean 4 形式化验证的可执行检查器（共 217 个 `leanchecker` 验证模块）。认证了 181 个稳定子码（最高至 `[[485,97,25]]` 与 `[[568,143,22]]`），通过 CNOT 重排将 12 轮 gross 码内存电路距离由 10 提升至最优 11，流式认证 two-gross 内存距离 16，并在分布式 CNOT 与量子隐形传态协议中发现被遗漏的权重 8 故障。
- **2026-12-01** · [Results of benchmark HYM140](AI4Science/Results%20of%20benchmark%20HYM140/)收录 Hy4 解答的 52 道开放数学题，以及 HyProver 另外 13 道题的解答和研究资产。[Hy4 轨迹](https://github.com/Tencent-Hunyuan/Hyra-results/releases/tag/hym140-hy4-trajectories)包含全部 416 轮。
- **2026-12-01** · [HyFF V1.5](AI4Science/hyff/)：面向分子与无机材料的 Flash / Pro 力场。Mol-Pro-V1.5 力误差 4.57 meV/Å，速度为 DPA4-Pro 的 15.5 倍；在 [Matbench Discovery](https://arxiv.org/abs/2308.14920) 上，Mat-Pro-V1.5 与已发表的最佳模型持平（CPS 0.938，自评），MD 速度为其 76 倍。
- **2026-11-26** · [HyProver](AI4Science/hyprover/)：面向纯数学的智能体工作流。
- **2026-11-20** · [HyEEG](AI4Science/hyeeg/)：电极布局无关的脑电基础模型，三个规模包揽六个冻结探测基准的前三名。
- **2026-11-04** · [HyPDE](AI4Science/hypde/): 3.559 亿参数的二维 PDE 基础模型，逐数据集微调后，单步、1-20 步和 21-60 步 VRMSE 的几何平均比（HyPDE/Walrus(12.9 亿参数)）分别为 0.83×、0.58× 和 0.46× 。
- **2026-11-03** · [hyqec](AI4Science/hyqec/)：证明了 qldpc-challenge 榜单 184 个非 CSS 码中 165 个的精确距离。
- **2026-11-02** · 发布 [Hyra 2.0](https://hy.tencent.ai/research/hyra2)，同时发布 [HyCell](AI4Science/hycell/)、[HyFF](AI4Science/hyff/)、[HyInv](AI4Science/hyinv/)、[HyPLM-Flash](AI4Science/hyplm_flash/)，以及关于 [Petty 猜想](AI4Science/petty_dimension_five/)和 [Yau 猜想](AI4Science/yau_circle_action_conjecture/)的新结果。

<details>
<summary>更早的动态</summary>

- **2026-08-19** · 三项新结果：[Beurling–Ahlfors 变换](AI4Science/beurling_ahlfors_bellman/)、[部分 Hadamard 矩阵](AI4Science/partial_hadamard_counting/)、[接近单位元的换位子](AI4Science/commutator_log_cubed/)。
- **2026-08-17** · [三维 Blaschke–Lebesgue 问题](AI4Science/3d_blaschke_lebesgue/)：经认证的下界缩小了剩余差距的 77.4%。
- **2026-07-29** · [和差集问题](https://github.com/linhaowei1/sum-diff-proof)完全解决：最优指数的上确界恰为 2。

</details>

完整发布说明见[动态归档](docs/NEWS.md)（英文）。

## 数学

开放问题上的新定理和改进的界，每项成果均附论文。

| 问题 | 此前状态 | Hyra | 产物 |
|---|---|---|---|
| 和差集指数，`\|A+A\|` 与 `\|A−A\|` | 未解决 | **解决**：上确界恰为 2，且不可达 | [证明](https://github.com/linhaowei1/sum-diff-proof) · [arXiv](https://arxiv.org/abs/2607.27199) |
| Petty 等距点集猜想 | 已证至 4 维（Makeev, 2005） | **证明 5 维情形** | [论文](AI4Science/petty_dimension_five/) |
| Yau 圆周作用猜想（无限制形式） | 未解决 | 7 维**反例** | [论文](AI4Science/yau_circle_action_conjecture/) |
| Results of benchmark HYM140 | 65 道开放问题 | Hy4 解答 **52** 道，HyProver 另外解答 **13** 道并提供研究资产 | [成果](AI4Science/Results%20of%20benchmark%20HYM140/) · [Hy4 轨迹](https://github.com/Tencent-Hunyuan/Hyra-results/releases/tag/hym140-hy4-trajectories) |
| Beurling–Ahlfors 变换的一致 `Lᵖ` 系数 ↓ | 1.575（Bañuelos–Janakiraman, 2008） | **1.523958** | [论文](AI4Science/beurling_ahlfors_bellman/) |
| 部分 Hadamard 矩阵计数的临界指数 ↓ | 3（Davis, 2026） | **2** | [论文](AI4Science/partial_hadamard_counting/) |
| 接近单位元的换位子，`O(logᵏ(1/ε))` ↓ | k = 4（Bilich，改进 Tao 的 k = 5） | **k = 3** | [论文](AI4Science/commutator_log_cubed/) |
| 三维 Blaschke–Lebesgue，`Vol/w³` 下界 ↑ | 0.380799（Nishioka, 2026） | **0.411040** | [论文](AI4Science/3d_blaschke_lebesgue/) |

## 开源模型

均由 Hyra 2.0 训练，随权重、推理代码和技术报告一同发布。

| 模型 | 领域 | 参数量 | 亮点 |
|---|---|---|---|
| [**HyFF**](AI4Science/hyff/) | 分子与材料力场 | 2.3M – 1.2B | 在 OMol25 上，23 个模型的速度–精度帕累托前沿全部由 HyFF 模型构成；在 [Matbench Discovery](https://arxiv.org/abs/2308.14920) 上，Mat-Pro-V1.5 与已发表的最佳模型持平（CPS 0.938，自评），MD 速度为其 76 倍。 |
| [**HyPLM-Flash**](AI4Science/hyplm_flash/) | 蛋白质语言模型 | 650M | ProteinGym 零样本 ρ = 0.409，与 ESM-2 650M 持平；单张 H20 每秒约嵌入 13 万个残基。 |
| [**HyInv**](AI4Science/hyinv/) | 蛋白质逆折叠 | 1.96M | ProteinMPNN 式架构，用结构奖励强化学习微调；可在 CPU 和 GPU 上运行。 |
| [**HyCell**](AI4Science/hycell/) | 单细胞表征 | 16.1M | 在 7 个未参与预训练的图谱上得分 0.735，与 Stack（0.736，218M）持平。 |
| [**HyPDE**](AI4Science/hypde/) | 二维 PDE 基础模型 | 355.9M | 逐数据集微调结果为，单步、1-20 步和 21-60 步 VRMSE 的几何平均比（HyPDE/Walrus(12.9 亿参数)）分别为 0.83×、0.58× 和 0.46×。 |
| [**HyEEG**](AI4Science/hyeeg/) | 脑电基础模型 | 3.25M – 25.2M | 在 6 个基准（17 个跨被试任务）上包揽前三。 |

## 基准纪录

每项基准的"此前最佳"是我们所知最强的已发表结果。箭头标明更优的方向。

| 领域 | 任务 | 指标 | 此前最佳 | Hyra |
|---|---|---|---|---|
| 分析 | [第一自相关不等式](AI4Science/autocorrelation_first/) | C₁ ↓ | 1.502870 [[TTT-Discover]](https://arxiv.org/abs/2601.16175) | **1.502850** |
| | [第二自相关不等式](AI4Science/autocorrelation_second/) | R ↑ | 0.962694 [[SimpleTES]](https://arxiv.org/abs/2604.19341) | **0.962901** |
| 组合 | [Erdős 最小重叠问题](AI4Science/erdos_min_overlap/) | C₅ ↓ | 0.380868 [[SimpleTES]](https://arxiv.org/abs/2604.19341) | **0.380859** |
| | [和集与差集](AI4Science/sums_diffs/) | C(A) ↑ | 1.14489 [[SimpleTES]](https://arxiv.org/abs/2604.19341) | **1.21079** |
| 几何 | [堆积纪录](AI4Science/packing_records/) | 打破纪录数 ↑ | – [[Packing Center]](https://erich-friedman.github.io/packing/) | **100** |
| 机器学习 | [最小 10 位数加法器](AI4Science/smallest_adder/) | 参数量 ↓ | 36 [[AdderBoard]](https://github.com/anadim/AdderBoard) | **15** |
| 药物设计 | [PARP1 分子对接](AI4Science/parp1_docking/) | 目标值 ↓ | −9.77（奥拉帕利） | **−10.60** |
| 量子计算 | [量子比特路由](AI4Science/qubit_routing/) | 新增 CNOT 数 ↓ | 269,037 [[SimpleTES]](https://arxiv.org/abs/2604.19341) | **258,369** |
| 时间序列 | [太阳黑子预测](AI4Science/sunspot_symbolic/) | 预测 R² ↑ | 0.47（持续性预测） | **0.78** |
| AI 研究 | [nanochat autoresearch](AI4AI/nanochat_autoresearch/) | val BPB ↓ | 0.9109 [[Recursive]](https://github.com/recursive-org/first-steps-toward-automated-ai-research) | **0.9015** |
| | [nanoGPT speedrun](AI4AI/nanogpt_speedrun/) | 训练耗时 ↓ | 77.5 s [[Recursive]](https://github.com/recursive-org/first-steps-toward-automated-ai-research) | **76.4 s** |
| | [SOL-ExecBench](AI4AI/sol_execbench/) | 得分 ↑ | 0.754 [[Recursive]](https://github.com/recursive-org/first-steps-toward-automated-ai-research) | **0.771** |

各指标定义、每个"此前最佳"数字的完整出处和统计日期见 [docs/RESULTS.md](docs/RESULTS.md)。
其中部分基准是持续更新的公开榜单，后来的提交可能以 Hyra 公开的解为起点。

## 科研工具

| 工具 | 功能 | 亮点 |
|---|---|---|
| [**FFDist**](AI4Science/ffdist/) | 统一量子码、多轮噪声电路与经典 LDPC 码的精确距离框架及 Lean 4 形式化验证检查器套件（`hyqec` 的进阶升级版） | 认证 **181** 个稳定子码，最高至 `[[485,97,25]]`（1.614 PB 流式认证）与 `[[568,143,22]]`；将 12 轮 gross 码内存距离提升至最优 **11**；流式认证 two-gross 内存距离 **16**；将分布式 BB CNOT 与隐形传态协议精确距离收紧至 **8**；7 个可执行检查器共对应 **217** 个 `leanchecker` 验证模块 |
| [**hyqec**](AI4Science/hyqec/) | 量子稳定子码精确距离的证明器，外加一个独立编写的检查器 | 为 qldpc-challenge 榜单上 **165 / 184** 个非 CSS 码给出精确距离（此前为 0），包括经 1246 亿个搜索节点认证的 `[[452,115,18]]` |
| [**HyProver**](AI4Science/hyprover/) | 面向纯数学的多智能体工作流 | 探索证明路线、提出中间猜想；证明经独立评审后才进入共享笔记本，笔记本记录证明之间的依赖 |

## AI4Fun

不参与榜单比较的创意与博弈演示：
面向 Botzone 的 [AlphaZero 式黑白棋程序](AI4Fun/reversi/)、五声部[《望春風》编曲](AI4Fun/music/)，
以及用 Blender 程序化生成的 [QQ 企鹅](AI4Fun/3d_penguin/)和[以混元标志为灵感的三维球体](AI4Fun/3d_hunyuan/)。

## 仓库结构

```text
Hyra-results/
├── AI4Science/          # 数学、科学纪录、模型与工具
│   ├── hyff/ hyplm_flash/ hyinv/ hycell/ hypde/ hyeeg/   # 开源模型（可 pip 安装）
│   ├── ffdist/ hyqec/ hyprover/                          # 科研工具
│   └── <task>/          # 每项数学成果或基准纪录一个目录
├── AI4AI/               # AI for AI：训练 speedrun 与 GPU 算子
├── AI4Fun/              # 创意与博弈演示
└── docs/                # 带出处的完整结果，以及动态归档
```

每个任务目录都有自己的 README，说明问题、结果、文件以及复现或核验方法。模型包可直接从 GitHub 安装，例如：

```bash
pip install "git+https://github.com/Tencent-Hunyuan/Hyra-results.git#subdirectory=AI4Science/hyff"
```

## 引用

```bibtex
@misc{hyra2026,
  title        = {Hyra: Hunyuan Research Agent},
  author       = {{Hyra Team}},
  year         = {2026},
  howpublished = {\url{https://hy.tencent.com/research/hyra}},
}
```

各模型与工具目录中另附各自的 `CITATION.cff` 或 BibTeX。

## 许可证

本仓库采用 [Apache License 2.0](LICENSE) 许可。源自上游项目的文件保留其原有声明。
