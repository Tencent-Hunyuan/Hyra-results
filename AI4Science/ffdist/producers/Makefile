CXX ?= g++
CXXFLAGS ?= -std=c++17 -O3
OMPFLAGS ?= -fopenmp
NVCC ?= nvcc
CUDA_ARCH ?= $(if $(NVCC_ARCH),$(NVCC_ARCH),sm_90)
NVCCFLAGS ?= -O3 -std=c++17 -arch=$(CUDA_ARCH) -Xcompiler -pthread,-fopenmp

BIN := bin
COMMON_INC := -Icommon

CODE_CPU_BINS := \
	$(BIN)/code_bnb \
	$(BIN)/code_bnb_q \
	$(BIN)/code_pack_q \
	$(BIN)/code_css_x

PL_CPU_BINS := \
	$(BIN)/pl_level1 \
	$(BIN)/pl_level2 \
	$(BIN)/pl_compact \
	$(BIN)/pl_to_compact

DIRECT_CPU_BINS := \
	$(BIN)/direct_bnb \
	$(BIN)/direct_q \
	$(BIN)/direct_pack_q \
	$(BIN)/direct_stream_gen \
	$(BIN)/direct_stream_check

GPU_BINS := \
	$(BIN)/code_gpu_server \
	$(BIN)/code_gpu_worker \
	$(BIN)/code_stream_q

CPU_BINS := $(CODE_CPU_BINS) $(PL_CPU_BINS) $(DIRECT_CPU_BINS)

.PHONY: all cpu gpu clean

all: cpu gpu

cpu: $(CPU_BINS)

gpu: $(GPU_BINS)

$(BIN):
	mkdir -p $(BIN)

# --- Static Stabilizer & CSS Code CPU Producers ---
$(BIN)/code_bnb: code_cpu/code_bnb.cpp common/manifest.hpp common/quotient_local.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $(COMMON_INC) $< -lpthread -o $@

$(BIN)/code_bnb_q: code_cpu/code_bnb_q.cpp common/manifest.hpp common/quotient_local.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $(COMMON_INC) $< -lpthread -o $@

$(BIN)/code_pack_q: code_cpu/code_pack_q.cpp common/manifest.hpp common/quotient_local.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $(COMMON_INC) $< -lpthread -o $@

$(BIN)/code_css_x: code_cpu/code_css_x.cpp common/manifest.hpp common/quotient_local.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $(COMMON_INC) $< -lpthread -o $@

# --- Project-and-Lift (PL) Circuit CPU Producers ---
$(BIN)/pl_level1: pl_cpu/pl_level1.cpp common/manifest.hpp common/quotient_local.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $(COMMON_INC) $< -lpthread -o $@

$(BIN)/pl_level2: pl_cpu/pl_level2.cpp common/manifest.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $(COMMON_INC) $< -lpthread -o $@

$(BIN)/pl_compact: pl_cpu/pl_compact.cpp common/manifest.hpp common/packing_kernel.hpp common/quotient_local.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $(COMMON_INC) $< -lpthread -o $@

$(BIN)/pl_to_compact: pl_cpu/pl_to_compact.cpp | $(BIN)
	$(CXX) $(CXXFLAGS) $< -o $@

# --- Direct Circuit & Classical Code CPU Producers ---
$(BIN)/direct_bnb: direct_cpu/direct_bnb.cpp | $(BIN)
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $< -o $@

$(BIN)/direct_q: direct_cpu/direct_q.cpp common/manifest.hpp common/quotient_local.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $(COMMON_INC) $< -lpthread -o $@

$(BIN)/direct_pack_q: direct_cpu/direct_pack_q.cpp common/manifest.hpp common/quotient_local.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $(COMMON_INC) $< -lpthread -o $@

$(BIN)/direct_stream_gen: direct_cpu/direct_stream_gen.cpp | $(BIN)
	$(CXX) $(CXXFLAGS) $< -lz -o $@

$(BIN)/direct_stream_check: direct_cpu/direct_stream_check.cpp common/gzip_reader.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) $(COMMON_INC) $< -lz -o $@

# --- CUDA GPU Streaming Producers ---
$(BIN)/code_gpu_server: code_gpu/code_gpu_server.cu code_gpu/code_gpu_worker.cu code_gpu/code_gpu_warp.cuh common/manifest.hpp | $(BIN)
	$(NVCC) $(NVCCFLAGS) -Icode_gpu $(COMMON_INC) $< -lpthread -o $@

$(BIN)/code_gpu_worker: code_gpu/code_gpu_worker.cu code_gpu/code_gpu_warp.cuh common/manifest.hpp | $(BIN)
	$(NVCC) $(NVCCFLAGS) -Icode_gpu $(COMMON_INC) $< -lpthread -o $@

$(BIN)/code_stream_q: code_gpu/code_stream_q.cpp common/manifest.hpp common/quotient_local.hpp | $(BIN)
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $(COMMON_INC) $< -lpthread -o $@

clean:
	rm -rf $(BIN)
