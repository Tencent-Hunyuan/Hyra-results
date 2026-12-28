.PHONY: all lean verify-lean proofs verify-proofs verify-all producers producers-cpu producers-gpu test clean

all: lean producers

lean:
	@bash -c 'source scripts/env.sh && cd lean && lake build'

verify-lean:
	@./scripts/verify_lean.sh

proofs: lean
	@bash -c 'source scripts/env.sh && cd lean_proofs && lake build'

verify-proofs:
	@./scripts/verify_proofs.sh

verify-all: verify-lean verify-proofs

producers:
	@$(MAKE) -C producers all

producers-cpu:
	@$(MAKE) -C producers cpu

producers-gpu:
	@$(MAKE) -C producers gpu

test:
	@./scripts/run_tests.sh

clean:
	@rm -rf lean/.lake/build lean_proofs/.lake/build producers/bin
	@find adapters -type d -name __pycache__ -exec rm -rf {} +
