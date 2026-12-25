# Swisher's supercongruence (F.3) for primes congruent to 3 modulo 4

Note: [PDF](paper/Fong-Swisher-F3.pdf), [LaTeX source](paper/Fong-Swisher-F3.tex). Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026. No human referee has checked the result.

**Source.** H. Swisher, *On the supercongruence conjectures of van Hamme*, Res. Math. Sci. 2 (2015), Art. 18, [arXiv:1504.01028](https://arxiv.org/abs/1504.01028), conjecture (F.3), cases 2 and 3.

Let S(m) = Σ_{k=0}^{m} (−1)ᵏ (8k+1) (1/4)ₖ³ / k!³. For every prime p ≡ 3 (mod 4) and every r ≥ 2, S(⌊pʳ/4⌋) ≡ p²·S(⌊pʳ⁻²/4⌋) modulo p^(3r−2) when r is even and modulo pʳ when r is odd (`P070.main_theorem`). These are the two cases of Swisher's (F.3) for p ≡ 3 (mod 4). The case p ≡ 1 (mod 4) was proved by Guo and Zudilin ([arXiv:2001.02311](https://arxiv.org/abs/2001.02311)), whose method also gives the even case modulo p^(2r); the even case with r = 2 was therefore already known. A claimed proof of the odd case by Jana and Kalita ([arXiv:2011.02762](https://arxiv.org/abs/2011.02762)) was withdrawn by its authors.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P070.lean` against a pinned Mathlib, confirms that the files contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P070.main_theorem` uses only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proofs with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/swisher-f3-supercongruence
cd swisher-f3-supercongruence
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorems are machine-checked.
