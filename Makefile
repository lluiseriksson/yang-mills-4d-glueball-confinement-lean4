.PHONY: check pdf sources statements entries kernel replay fresh oracles
export PYTHONDONTWRITEBYTECODE := 1
export GIT_OPTIONAL_LOCKS := 0

check:
	python3 -W error verify/verify_zero_float.py
	pytest -W error -q
	python3 -W error verify/check_package.py
	sha256sum --strict --check SHA256SUMS --quiet

pdf:
	python3 -W error verify/check_package.py --pdf

sources:
	python3 -W error verify/check_package.py --sources

statements:
	python3 -W error verify/replay.py statements

entries:
	python3 -W error verify/replay.py entries

kernel:
	python3 -W error verify/replay.py kernel

replay:
	python3 -W error verify/replay.py all

fresh:
	python3 -W error verify/replay.py --fresh

oracles:
	python3 -W error verify/replay.py oracles
