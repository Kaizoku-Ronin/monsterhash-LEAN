# Round-count experiments for MonsterHash v1.0

These experiments set v1.0's round count at 16. The cheapest known algebraic attack reaches the generic 2¹²⁷ level at 10 rounds. It would still need 15 rounds if every fold sign came free. The results are estimates, not proofs.

## The model

`model.py` is the round an algebraic attacker would most like to face:
- every fold call has a fixed sign, so the fold is a polynomial map;
- the cross-mix's two XORs are replaced by additions of the same masks.

Everything else is v1.0's round with its 16 round keys. With the true signs, the model equals the real round with XOR replaced by addition, checked on 200 random states. `real_perm_signs` runs the real permutation, with true signs and true XORs, and records its 80 fold signs.

## The experiments

| Script | Question | Result (output file) |
|---|---|---|
| `e1_formal.py` | How fast does the degree grow? | ×32 per round, or ×31 when the round's matrix swaps the rate words. After 16 rounds the rate words have degree about 2^78.7 and 2^77.7. The degree formula matches exact FLINT computations for 1–5 rounds at 2¹²⁷ − 1 and 2⁶¹ − 1 (`e1.out`). |
| `e2_solutions.py` | How many solutions D does a fixed-sign preimage system have? | D is a quarter of Bézout's bound at every stage measured, after round 1 and after each Feistel step of round 2, up to D = 16,384. Each fold multiplies D by 4, and all solutions are distinct (`e2.out`). |
| `e3_signs.py` | Can an attacker predict the fold signs? | With the initial value in the capacity, only round 1's first sign is fixed. The other 79 show no bias or correlation over 131,072 calls (`e3_signs.out`). With a random state, none is fixed (`e3_random.out`). |
| `e4_toy_attack.py` | Does the attack work as modelled? | At p = 8191 it breaks one round with 16 sign patterns and 1,120 candidate solutions. It finds exactly the preimage that brute force finds among 67 million inputs (`e4.out`). |
| `e5_cost.py` | How many rounds are needed? | Work ≥ 2^(5r − 1) sign patterns × D, counted in field operations against 2^135.4, the generic 2¹²⁷ calls. Model A needs 10 rounds; model B, with every sign free, needs 15. v1.0 has 16 (`e5_cost.out`). |
| `e6_tier521.py` | How many rounds does the 2⁵²¹ − 1 tier need? | E5's model, unchanged, with the tier's own round keys and a 2²⁵⁶ target: 2²⁵⁶ calls of 21 multiplications a round, about 2^265.3 field operations at 29 rounds. Model A needs 19 rounds; model B needs 28. v1.0's rule, model B plus one round, gives 29, which MonsterHash-521 has. The full 2⁵²¹ would need 55 (`e6_tier521.out`). |

## Limits

- **One attack family.** Other algebraic methods and bit-level attacks are not covered.
- **Small sizes.** D is measured up to 16,384 and extrapolated with Bézout's bound. Degrees are exact up to 5 rounds.
- **XORs removed.** The model drops the XORs, which favours the attacker, since the real XORs have no low-degree form over 𝔽ₚ.

## Running them

```sh
pip install python-flint numpy   # python-flint 0.9
python3 e1_formal.py measure5    # about 40 s
python3 e2_solutions.py 4        # about 7 min; the last stage dominates
python3 e3_signs.py 131072 cico  # about 30 s
python3 e3_signs.py 32768 random
python3 e4_toy_attack.py         # about 15 s
python3 e5_cost.py
python3 e6_tier521.py
```
