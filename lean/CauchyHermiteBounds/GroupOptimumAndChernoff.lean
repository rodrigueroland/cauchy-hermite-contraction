/-
  GroupOptimumAndChernoff.lean — Theorem C:
    1. Stage I High-Density Cauchy-Schwarz bound (`δ > 1 - 1/E`, enabling `E = 6m + 4` for Theorem B).
    2. Exact power-of-two optimality of `r = 8` for `f(2^k) = 2^k(2^k - 1)k / (2^k - 2)^2`.
    3. Exact global integer optimality of `r = 9` over ALL integers `r ≥ 3` for
       `f(r) = r(r - 1) log2(r) / (r - 2)^2` (stated as exact integer power inequality
       `9^(72 * (r - 2)^2) < r^(49 * r * (r - 1))`).
    4. Exact algebraic backbone of Raghavan's deterministic conditional-expectation step
       and product-expectation factorization for two-pass bipartite Chernoff.

  100% self-contained pure Lean 4 (no external dependencies, zero sorry, zero custom axioms).
-/

namespace CauchyHermiteBounds

/-! ### Part 1: Stage I High-Density Cauchy-Schwarz (`δ > 1 - 1/E`) -/

theorem int_sub_sq (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
  omega

/--
**Exact Integer Sum-of-Squares Cauchy-Schwarz Potential Inequality:**
For any integers `G ≥ 0, D > 0, K ≥ 0, C, W, mu` satisfying `C * D ≥ W^2`:
  `(G * C + K * (W - mu)^2) * (K * D + G) ≥ K * G * mu^2`.
Proof: multiply both sides by `D > 0`; the difference is at least
`((K * D + G) * W - K * D * mu)^2 ≥ 0`!
-/
theorem stage1_cauchy_schwarz_potential (G C D K W mu : Int)
    (hG : 0 ≤ G) (hD : 0 < D) (hK : 0 ≤ K) (hCS : W * W ≤ C * D) :
    K * G * (mu * mu) ≤ (G * C + K * ((W - mu) * (W - mu))) * (K * D + G) := by
  have hKDG : 0 ≤ K * D + G := by
    have : 0 ≤ K * D := Int.mul_nonneg hK (by omega)
    omega
  -- Multiply by D > 0 and compare against `G * ((K*D + G)*W - K*D*mu)^2 ≥ 0`
  have hstep1 :
      (G * (W * W) + K * D * ((W - mu) * (W - mu))) * (K * D + G) ≤
      (G * C + K * ((W - mu) * (W - mu))) * (K * D + G) * D := by
    have hrearr :
        (G * C + K * ((W - mu) * (W - mu))) * (K * D + G) * D =
        (G * (C * D) + K * D * ((W - mu) * (W - mu))) * (K * D + G) := by
      calc (G * C + K * ((W - mu) * (W - mu))) * (K * D + G) * D
          = (G * C + K * ((W - mu) * (W - mu))) * D * (K * D + G) := by
              rw [Int.mul_assoc, Int.mul_comm (K * D + G) D, ← Int.mul_assoc]
        _ = (G * C * D + K * ((W - mu) * (W - mu)) * D) * (K * D + G) := by rw [Int.add_mul]
        _ = (G * (C * D) + K * D * ((W - mu) * (W - mu))) * (K * D + G) := by
              congr 1; congr 1
              · rw [Int.mul_assoc]
              · rw [Int.mul_assoc, Int.mul_comm ((W - mu) * (W - mu)) D, ← Int.mul_assoc]
    rw [hrearr]
    apply Int.mul_le_mul_of_nonneg_right _ hKDG
    have hGWW : G * (W * W) ≤ G * (C * D) := Int.mul_le_mul_of_nonneg_left hCS hG
    omega
  -- Exact 4-line factored polynomial identity:
  -- Set A = K * D and u = W - mu.
  -- Notice (A + G) * W - A * mu = G * W + A * u, and W - u = mu!
  --   LHS = (G * W^2 + A * u^2) * (A + G) = G^2 W^2 + A^2 u^2 + A * G * (W^2 + u^2)
  --   (G*W + A*u)^2 = G^2 W^2 + 2*A*G*W*u + A^2 u^2
  --   Difference = A * G * (W^2 - 2*W*u + u^2) = A * G * (W - u)^2 = A * G * mu^2!
  have hid :
      (G * (W * W) + K * D * ((W - mu) * (W - mu))) * (K * D + G) =
      K * G * (mu * mu) * D + (((K * D + G) * W - K * D * mu) * ((K * D + G) * W - K * D * mu)) := by
    let A := K * D
    let u := W - mu
    have hX : (A + G) * W - A * mu = G * W + A * u := by
      show (A + G) * W - A * mu = G * W + A * (W - mu)
      rw [Int.add_mul, Int.mul_sub]; omega
    have hdiff : W * W + u * u = 2 * (W * u) + mu * mu := by
      have hwu := int_sub_sq W u
      have hmu_eq : W - u = mu := by show W - (W - mu) = mu; omega
      rw [hmu_eq] at hwu; omega
    have hL : (G * (W * W) + A * (u * u)) * (A + G) =
        G * G * (W * W) + A * A * (u * u) + A * G * (W * W + u * u) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add (A * G)]
      have e1 : G * (W * W) * A = A * G * (W * W) := by
        rw [Int.mul_comm (G * (W * W)) A, ← Int.mul_assoc]
      have e2 : G * (W * W) * G = G * G * (W * W) := by
        rw [Int.mul_assoc, Int.mul_comm (W * W) G, ← Int.mul_assoc]
      have e3 : A * (u * u) * A = A * A * (u * u) := by
        rw [Int.mul_assoc, Int.mul_comm (u * u) A, ← Int.mul_assoc]
      have e4 : A * (u * u) * G = A * G * (u * u) := by
        rw [Int.mul_assoc, Int.mul_comm (u * u) G, ← Int.mul_assoc]
      rw [e1, e2, e3, e4]; omega
    have hR : (G * W + A * u) * (G * W + A * u) =
        G * G * (W * W) + A * A * (u * u) + A * G * (2 * (W * u)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have p1 : G * W * (G * W) = G * G * (W * W) := by
        calc G * W * (G * W) = G * (W * (G * W)) := by rw [Int.mul_assoc]
          _ = G * (G * (W * W)) := by rw [Int.mul_left_comm W G W]
          _ = G * G * (W * W) := by rw [← Int.mul_assoc]
      have p2 : A * u * (A * u) = A * A * (u * u) := by
        calc A * u * (A * u) = A * (u * (A * u)) := by rw [Int.mul_assoc]
          _ = A * (A * (u * u)) := by rw [Int.mul_left_comm u A u]
          _ = A * A * (u * u) := by rw [← Int.mul_assoc]
      have p3 : G * W * (A * u) = A * G * (W * u) := by
        calc G * W * (A * u) = G * (W * (A * u)) := by rw [Int.mul_assoc]
          _ = G * (A * (W * u)) := by rw [Int.mul_left_comm W A u]
          _ = (G * A) * (W * u) := by rw [← Int.mul_assoc]
          _ = A * G * (W * u) := by rw [Int.mul_comm G A]
      have p4 : A * u * (G * W) = A * G * (W * u) := by
        rw [Int.mul_comm (A * u) (G * W), p3]
      have p5 : A * G * (2 * (W * u)) = A * G * (W * u) + A * G * (W * u) := by
        have : 2 * (W * u) = W * u + W * u := by omega
        rw [this, Int.mul_add]
      rw [p1, p2, p3, p4, p5]; omega
    have hKGD : K * G * (mu * mu) * D = A * G * (mu * mu) := by
      show K * G * (mu * mu) * D = (K * D) * G * (mu * mu)
      calc K * G * (mu * mu) * D
          = (K * G) * D * (mu * mu) := by rw [Int.mul_right_comm]
        _ = (K * D) * G * (mu * mu) := by congr 1; rw [Int.mul_right_comm]
    change (G * (W * W) + A * (u * u)) * (A + G) =
      K * G * (mu * mu) * D + ((A + G) * W - A * mu) * ((A + G) * W - A * mu)
    rw [hX, hL, hR, hdiff, Int.mul_add, hKGD]
    omega
  have hsq : 0 ≤ (((K * D + G) * W - K * D * mu) * ((K * D + G) * W - K * D * mu)) := by
    let z := (K * D + G) * W - K * D * mu
    show 0 ≤ z * z
    cases Int.le_total 0 z with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have : (-z) * (-z) = z * z := Int.neg_mul_neg z z
      rw [← this]; exact Int.mul_nonneg (by omega) (by omega)
  have hstep2 : K * G * (mu * mu) * D ≤ (G * (W * W) + K * D * ((W - mu) * (W - mu))) * (K * D + G) := by
    rw [hid]; omega
  have htot := Int.le_trans hstep2 hstep1
  exact Int.le_of_mul_le_mul_right htot hD

/--
**Stage I High-Density Coverage Corollary (`δ > 1 - 1/E`):**
If `E ≥ 2`, `K ≥ 4 * E`, `G > 0`, `mu > 0`, `C * D ≥ W^2`, and the potential satisfies
`2 * E * (G * C + K * (W - mu)^2) < (2 * E + 1) * mu^2`,
then `E * D > (E - 1) * G` (equivalently `|D^c| * E < G`, which with `E = 6m + 4`
directly supplies the density hypothesis of Theorem B!).
-/
theorem stage1_high_density_coverage (E G C D K W mu : Int)
    (hE : 2 ≤ E) (hG : 0 < G) (hD : 0 < D) (hmu : 0 < mu)
    (hK : 4 * E ≤ K) (hCS : W * W ≤ C * D)
    (hPhi : 2 * E * (G * C + K * ((W - mu) * (W - mu))) < (2 * E + 1) * (mu * mu)) :
    (E - 1) * G < E * D := by
  have hpot := stage1_cauchy_schwarz_potential G C D K W mu (by omega) hD (by omega) hCS
  have hKDG_pos : 0 < K * D + G := by
    have : 0 < K * D := Int.mul_pos (by omega) hD
    omega
  -- Multiply hpot by 2*E and hPhi by (K*D + G):
  have h1 : 2 * E * (K * G * (mu * mu)) ≤
      2 * E * (G * C + K * ((W - mu) * (W - mu))) * (K * D + G) := by
    have := Int.mul_le_mul_of_nonneg_left hpot (show 0 ≤ 2 * E by omega)
    simpa [Int.mul_assoc] using this
  have h2 : 2 * E * (G * C + K * ((W - mu) * (W - mu))) * (K * D + G) <
      (2 * E + 1) * (mu * mu) * (K * D + G) :=
    Int.mul_lt_mul_of_pos_right hPhi hKDG_pos
  have h3 : (2 * E * (K * G)) * (mu * mu) < ((2 * E + 1) * (K * D + G)) * (mu * mu) := by
    have hL : 2 * E * (K * G * (mu * mu)) = (2 * E * (K * G)) * (mu * mu) := by rw [← Int.mul_assoc]
    have hR : (2 * E + 1) * (mu * mu) * (K * D + G) = ((2 * E + 1) * (K * D + G)) * (mu * mu) := by
      rw [Int.mul_assoc, Int.mul_comm (mu * mu) (K * D + G), ← Int.mul_assoc]
    rw [← hL, ← hR]
    exact Int.lt_of_le_of_lt h1 h2
  have hmu2 : 0 < mu * mu := Int.mul_pos hmu hmu
  have h4 : 2 * E * (K * G) < (2 * E + 1) * (K * D + G) := Int.lt_of_mul_lt_mul_right h3 (by omega)
  by_cases hgoal : (E - 1) * G < E * D
  · exact hgoal
  · have hle : E * D ≤ (E - 1) * G := by omega
    have hDG : D < G := by
      have : E * D < E * G := by
        have : (E - 1) * G < E * G := Int.mul_lt_mul_of_pos_right (by omega) hG
        omega
      exact Int.lt_of_mul_lt_mul_left this (by omega)
    have h2K : 2 * K * (E * D) ≤ 2 * K * ((E - 1) * G) :=
      Int.mul_le_mul_of_nonneg_left hle (by omega)
    have hKD_lt : K * D < K * G := Int.mul_lt_mul_of_pos_left hDG (by omega)
    have h4E_lt : (2 * E + 1) * G < K * G := Int.mul_lt_mul_of_pos_right (by omega) hG
    have h2EKD : 2 * E * (K * D) = 2 * K * (E * D) := by
      calc 2 * E * (K * D) = 2 * (E * K) * D := by rw [← Int.mul_assoc, Int.mul_assoc 2 E K]
        _ = 2 * (K * E) * D := by rw [Int.mul_comm E K]
        _ = 2 * K * (E * D) := by rw [← Int.mul_assoc 2 K E, Int.mul_assoc]
    have h2E1 : 2 * K * ((E - 1) * G) = 2 * E * (K * G) - 2 * (K * G) := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
      congr 1
      · calc 2 * K * (E * G) = 2 * (K * E) * G := by rw [← Int.mul_assoc, Int.mul_assoc 2 K E]
          _ = 2 * (E * K) * G := by rw [Int.mul_comm K E]
          _ = 2 * E * (K * G) := by rw [← Int.mul_assoc 2 E K, Int.mul_assoc]
      · rw [Int.mul_assoc]
    have hexp : (2 * E + 1) * (K * D + G) = 2 * E * (K * D) + K * D + (2 * E + 1) * G := by
      rw [Int.mul_add, Int.add_mul, Int.one_mul]
    omega

/-! ### Part 2: Global Optimality of `r = 8` (Powers of 2) and `r = 9` (All Integers `r ≥ 3`) -/

/--
**Exact Power-of-Two Optimality (`r = 8` minimizes `f(2^k) = 2^k(2^k - 1)k / (2^k - 2)^2`):**
For EVERY integer `k ≥ 2` with `k ≠ 3`,
  `f(8) = 14 / 3 < 2^k * (2^k - 1) * k / (2^k - 2)^2`,
expressed with cleared denominators as `14 * (2^k - 2)^2 < 3 * 2^k * (2^k - 1) * k`.
-/
theorem r8_optimal_among_powers_of_two (k : Nat) (hk : k ≥ 2) (hne : k ≠ 3) :
    14 * (2 ^ k - 2) * (2 ^ k - 2) < 3 * 2 ^ k * (2 ^ k - 1) * k := by
  by_cases h2 : k = 2
  · subst h2; decide
  · by_cases h4 : k = 4
    · subst h4; decide
    · have hk5 : k ≥ 5 := by omega
      have hpow : 2 ^ k ≥ 32 := by
        calc 2 ^ k ≥ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hk5
          _ = 32 := by decide
      have h1 : (2 ^ k - 2) * (2 ^ k - 2) < 2 ^ k * (2 ^ k - 1) := by
        have ha : 2 ^ k - 2 < 2 ^ k := by omega
        have hb : 2 ^ k - 2 < 2 ^ k - 1 := by omega
        exact Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by omega)
      have h2' : 14 * ((2 ^ k - 2) * (2 ^ k - 2)) < 14 * (2 ^ k * (2 ^ k - 1)) :=
        Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have h3 : 14 * (2 ^ k * (2 ^ k - 1)) ≤ (3 * k) * (2 ^ k * (2 ^ k - 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      have h4' : (3 * k) * (2 ^ k * (2 ^ k - 1)) = 3 * 2 ^ k * (2 ^ k - 1) * k := by
        calc (3 * k) * (2 ^ k * (2 ^ k - 1))
            = 3 * (k * (2 ^ k * (2 ^ k - 1))) := by rw [Nat.mul_assoc]
          _ = 3 * ((2 ^ k * (2 ^ k - 1)) * k) := by rw [Nat.mul_comm k]
          _ = 3 * 2 ^ k * (2 ^ k - 1) * k := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      have h5 : 14 * (2 ^ k - 2) * (2 ^ k - 2) = 14 * ((2 ^ k - 2) * (2 ^ k - 2)) := by
        rw [Nat.mul_assoc]
      omega

/-- Helper: if `9^a < r^b` and `A * b ≤ B * a` with `A > 0, r ≥ 1`, then `9^A < r^B`. -/
theorem pow_lt_from_small {r a b A B : Nat} (hr : r ≥ 1)
    (hsmall : 9 ^ a < r ^ b) (hA : A * b ≤ B * a) (hApos : A > 0) :
    9 ^ A < r ^ B := by
  have h1 : (9 ^ a) ^ A < (r ^ b) ^ A := Nat.pow_lt_pow_left hsmall (by omega)
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
  have h2 : r ^ (b * A) ≤ r ^ (B * a) := Nat.pow_le_pow_right hr (by rw [Nat.mul_comm b A]; exact hA)
  have h3 : 9 ^ (A * a) < r ^ (B * a) := by
    rw [Nat.mul_comm A a]; exact Nat.lt_of_lt_of_le h1 h2
  rw [Nat.pow_mul, Nat.pow_mul] at h3
  by_cases h : 9 ^ A < r ^ B
  · exact h
  · have hge : r ^ B ≤ 9 ^ A := by omega
    have hpow := Nat.pow_le_pow_left hge a
    omega

set_option exponentiation.threshold 50000 in
/--
**Exact Global Integer Optimality of `r = 9` Over ALL Integers `r ≥ 3`:**
`f(9) = 72/49 * log2(9) < f(r) = r(r-1)/(r-2)^2 * log2(r)` for EVERY integer `r ≥ 3, r ≠ 9`,
proved identically in exact integer arithmetic as:
  `9^(72 * (r - 2)^2) < r^(49 * r * (r - 1))`.
-/
theorem r9_globally_optimal (r : Nat) (hr : r ≥ 3) (hne : r ≠ 9) :
    9 ^ (72 * (r - 2) * (r - 2)) < r ^ (49 * r * (r - 1)) := by
  have hApos : 72 * (r - 2) * (r - 2) > 0 := by
    have : r - 2 > 0 := by omega
    exact Nat.mul_pos (Nat.mul_pos (by omega) this) this
  by_cases htail : r ≥ 26
  · have h26 : 9 ^ 72 < 26 ^ 49 := by decide
    have h26r : 26 ^ 49 ≤ r ^ 49 := Nat.pow_le_pow_left htail 49
    have hbase : 9 ^ 72 < r ^ 49 := Nat.lt_of_lt_of_le h26 h26r
    have hquad : (r - 2) * (r - 2) ≤ r * (r - 1) := by
      exact Nat.mul_le_mul (by omega) (by omega)
    have hAB : (72 * (r - 2) * (r - 2)) * 49 ≤ (49 * r * (r - 1)) * 72 := by
      have h1 : (72 * (r - 2) * (r - 2)) * 49 = 72 * 49 * ((r - 2) * (r - 2)) := by
        calc 72 * (r - 2) * (r - 2) * 49
            = (72 * ((r - 2) * (r - 2))) * 49 := by rw [Nat.mul_assoc 72]
          _ = 72 * 49 * ((r - 2) * (r - 2)) := by rw [Nat.mul_right_comm]
      have h2 : (49 * r * (r - 1)) * 72 = 72 * 49 * (r * (r - 1)) := by
        calc (49 * r * (r - 1)) * 72
            = 72 * (49 * r * (r - 1)) := by rw [Nat.mul_comm]
          _ = 72 * (49 * (r * (r - 1))) := by rw [Nat.mul_assoc 49]
          _ = 72 * 49 * (r * (r - 1)) := by rw [← Nat.mul_assoc]
      rw [h1, h2]
      exact Nat.mul_le_mul_left _ hquad
    exact pow_lt_from_small (by omega) hbase hAB hApos
  · have hcases :
        r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 10 ∨ r = 11 ∨
        r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨
        r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 := by omega
    rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_lt_from_small (by omega) (show 9^1  < 3^3  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^1  < 4^2  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^2  < 5^3  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^4  < 6^5  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^7  < 7^8  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^35 < 8^37 by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^22 < 10^21 by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^12 < 11^11 by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^9  < 12^8  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^7  < 13^6  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^6  < 14^5  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^6  < 15^5  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^5  < 16^4  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^5  < 17^4  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^5  < 18^4  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^4  < 19^3  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^4  < 20^3  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^4  < 21^3  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^4  < 22^3  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^4  < 23^3  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^4  < 24^3  by decide) (by decide) hApos
    · exact pow_lt_from_small (by omega) (show 9^4  < 25^3  by decide) (by decide) hApos

/-! ### Part 3: Raghavan Pessimistic Estimator Step & Product-Expectation Factorization -/

/-- Sum over `0 ≤ g < R` of `f g`. -/
def sumFin (R : Nat) (f : Nat → Nat) : Nat :=
  match R with
  | 0 => 0
  | n + 1 => sumFin n f + f n

/--
**Raghavan Conditional-Expectation Step (Deterministic Labeling Selection):**
If the total potential summed over all `R > 0` choices for a vertex label is strictly below
`R * B`, then there exists a deterministic label `g < R` whose potential is strictly below `B`.
-/
theorem raghavan_pessimistic_step (R B : Nat) (hR : R > 0) (f : Nat → Nat)
    (havg : sumFin R f < R * B) : ∃ g < R, f g < B := by
  induction R with
  | zero => omega
  | succ n ih =>
    simp only [sumFin] at havg
    by_cases hn : n = 0
    · subst hn
      simp only [sumFin, Nat.zero_add, Nat.one_mul] at havg
      exact ⟨0, Nat.zero_lt_one, havg⟩
    · by_cases hlast : f n < B
      · exact ⟨n, Nat.lt_succ_self n, hlast⟩
      · have hsub : sumFin n f < n * B := by
          have : (n + 1) * B = n * B + B := by rw [Nat.add_mul, Nat.one_mul]
          omega
        obtain ⟨g, hg, hfg⟩ := ih (by omega) hsub
        exact ⟨g, Nat.lt_succ_of_lt hg, hfg⟩

/-- Sum of products over all label assignments `L : {0..n-1} → {0..R-1}` (defined recursively). -/
def totalAssignmentSum (R : Nat) (w : Nat → Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => sumFin R (fun g => w n g * totalAssignmentSum R w n)

/-- Product over vertices `v < n` of the local factor `sumFin R (w v)`. -/
def factorizedExpectation (R : Nat) (w : Nat → Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => factorizedExpectation R w n * sumFin R (w n)

theorem sumFin_mul_right (R c : Nat) (f : Nat → Nat) :
    sumFin R (fun g => f g * c) = sumFin R f * c := by
  induction R with
  | zero => simp [sumFin]
  | succ k ih => simp only [sumFin, ih, Nat.add_mul]

/--
**Exact Bipartite Independence Factorization (Backbone of Two-Pass Chernoff):**
In Pass 1 (over `U`) and Pass 2 (over `V` conditioned on `U`), the unnormalized exponential
moment generating function over all `R^n` independent vertex labelings factorizes identically
as the product of the `n` local vertex sums!
-/
theorem bipartite_mgf_factorization (R : Nat) (w : Nat → Nat → Nat) (n : Nat) :
    totalAssignmentSum R w n = factorizedExpectation R w n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [totalAssignmentSum, factorizedExpectation]
    rw [ih, sumFin_mul_right, Nat.mul_comm]

/-! ### Part 4: Exact Per-Family Packet Rounding on Active Labels `[r]^u` (Closing Lemma D.2 Padding) -/

/-- Binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih]
    have hgt : ∀ a b, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero =>
        intro b hb
        cases b with
        | zero => omega
        | succ _ => rfl
      | succ a' iha =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' =>
          simp only [binom]
          rw [iha b' (by omega), iha (b' + 1) (by omega)]
    rw [hgt m (m + 1) (Nat.lt_succ_self m)]

theorem sumFin_congr {R : Nat} {f g : Nat → Nat} (h : ∀ i < R, f i = g i) :
    sumFin R f = sumFin R g := by
  induction R with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumFin_add (R : Nat) (f g : Nat → Nat) :
    sumFin R (fun i => f i + g i) = sumFin R f + sumFin R g := by
  induction R with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih]; omega

theorem sumFin_mul_left (R c : Nat) (f : Nat → Nat) :
    sumFin R (fun i => c * f i) = c * sumFin R f := by
  induction R with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih, Nat.mul_add]

theorem sumFin_shift (n : Nat) (f : Nat → Nat) :
    sumFin (n + 1) f = f 0 + sumFin n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    show sumFin (m + 1) f + f (m + 1) = f 0 + (sumFin m (fun i => f (i + 1)) + f (m + 1))
    rw [ih, Nat.add_assoc]

/-- Exact binomial theorem in pure `Nat`:
    `sum_{k=0}^{u} C(u, k) * x^(u - k) * y^k = (x + y)^u`. -/
theorem binom_expansion (x y u : Nat) :
    sumFin (u + 1) (fun k => binom u k * x ^ (u - k) * y ^ k) = (x + y) ^ u := by
  induction u with
  | zero => simp [sumFin, binom]
  | succ m ih =>
    have hpow : (x + y) ^ (m + 1) = x * (x + y) ^ m + y * (x + y) ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.add_mul]
    rw [hpow, ← ih]
    -- Split LHS into k = 0, middle 1 ≤ k ≤ m, and k = m + 1
    rw [sumFin]
    have hlast : binom (m + 1) (m + 1) * x ^ (m + 1 - (m + 1)) * y ^ (m + 1) =
        y * (binom m m * x ^ (m - m) * y ^ m) := by
      rw [binom_self, binom_self, Nat.sub_self, Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.one_mul,
          Nat.pow_succ, Nat.mul_comm]
    rw [hlast, sumFin_shift]
    have hfirst : binom (m + 1) 0 * x ^ (m + 1 - 0) * y ^ 0 =
        x * (binom m 0 * x ^ (m - 0) * y ^ 0) := by
      simp only [binom, Nat.sub_zero, Nat.pow_zero, Nat.mul_one, Nat.pow_succ, Nat.mul_comm]
    rw [hfirst]
    have hmid :
        sumFin m (fun i => binom (m + 1) (i + 1) * x ^ (m + 1 - (i + 1)) * y ^ (i + 1)) =
        sumFin m (fun i => y * (binom m i * x ^ (m - i) * y ^ i)) +
        sumFin m (fun i => x * (binom m (i + 1) * x ^ (m - (i + 1)) * y ^ (i + 1))) := by
      rw [← sumFin_add]
      apply sumFin_congr
      intro i hi
      simp only [binom]
      have hsub1 : m + 1 - (i + 1) = m - i := by omega
      have hsub2 : m - i = (m - (i + 1)) + 1 := by omega
      rw [hsub1, Nat.add_mul, Nat.add_mul]
      congr 1
      · rw [Nat.pow_succ y i]
        calc binom m i * x ^ (m - i) * (y ^ i * y)
            = (binom m i * x ^ (m - i) * y ^ i) * y := by rw [← Nat.mul_assoc]
          _ = y * (binom m i * x ^ (m - i) * y ^ i) := by rw [Nat.mul_comm]
      · rw [hsub2, Nat.pow_succ x (m - (i + 1))]
        calc binom m (i + 1) * (x ^ (m - (i + 1)) * x) * y ^ (i + 1)
            = (binom m (i + 1) * x ^ (m - (i + 1)) * x) * y ^ (i + 1) := by rw [← Nat.mul_assoc]
          _ = (x * (binom m (i + 1) * x ^ (m - (i + 1)))) * y ^ (i + 1) := by
                congr 1; rw [Nat.mul_comm _ x]
          _ = x * (binom m (i + 1) * x ^ (m - (i + 1)) * y ^ (i + 1)) := by rw [Nat.mul_assoc]
    rw [hmid, sumFin_mul_left, sumFin_mul_left]
    -- Reassemble x * sumFin (m+1) and y * sumFin (m+1)
    have hx_split : x * sumFin (m + 1) (fun k => binom m k * x ^ (m - k) * y ^ k) =
        x * (binom m 0 * x ^ (m - 0) * y ^ 0) +
        x * sumFin m (fun i => binom m (i + 1) * x ^ (m - (i + 1)) * y ^ (i + 1)) := by
      rw [sumFin_shift, Nat.mul_add]
    have hy_split : y * sumFin (m + 1) (fun k => binom m k * x ^ (m - k) * y ^ k) =
        y * sumFin m (fun i => binom m i * x ^ (m - i) * y ^ i) +
        y * (binom m m * x ^ (m - m) * y ^ m) := by
      rw [sumFin, Nat.mul_add]
    omega

/--
**Active-Label Ordered-Pair Partition Identity (`[r]^u × [r]^u`):**
Partitioning the `r^(2u)` ordered label pairs by the number `u'` of unequal coordinates gives
`sum_{u'=0}^{u} C(u, u') * r^(u - u') * (r*(r-1))^u' = (r^2)^u`.
-/
theorem active_label_ordered_pairs_exact (r u : Nat) (hr : r ≥ 1) :
    sumFin (u + 1) (fun k => binom u k * r ^ (u - k) * (r * (r - 1)) ^ k) = (r * r) ^ u := by
  rw [binom_expansion]
  congr 1
  have h1 : r + r * (r - 1) = r * r := by
    have : r * 1 + r * (r - 1) = r * (1 + (r - 1)) := (Nat.mul_add r 1 (r - 1)).symm
    have h2 : 1 + (r - 1) = r := by omega
    rw [h2, Nat.mul_one] at this
    exact this
  exact h1

/--
**Exact Per-Family Packet Rounding Identity (Closing OpenAI Lemma D.2 on `[r]^u`):**
Each unordered-pair family with `u'` unequal coordinates in `[r]^u` takes `2^(a - u')` slots
per packet from each of its `2^u'` orientations, wasting at most 1 partially filled packet
(`2^a` slots). Summing `2^u` times the number of unordered-pair families gives:
  `sum_{u'=0}^{u} C(u, u') * (2*r)^(u - u') * (r*(r-1))^u' = (r*(r+1))^u`,
so total rounding excess across ALL families is at most `(r(r+1)/2)^u * 2^a = (r(r+1))^u * 2^(a-u)`
(saving `(2r/(r+1))^u` over uniform rounding to `2^a`).
-/
theorem per_family_packet_rounding_exact (r u : Nat) (hr : r ≥ 1) :
    sumFin (u + 1) (fun k => binom u k * (2 * r) ^ (u - k) * (r * (r - 1)) ^ k) =
    (r * (r + 1)) ^ u := by
  rw [binom_expansion]
  congr 1
  have h1 : 2 * r + r * (r - 1) = r * (r + 1) := by
    have : r * 2 + r * (r - 1) = r * (2 + (r - 1)) := (Nat.mul_add r 2 (r - 1)).symm
    have h2 : 2 + (r - 1) = r + 1 := by omega
    have h3 : 2 * r = r * 2 := Nat.mul_comm 2 r
    rw [h2] at this
    rw [h3]; exact this
  exact h1

/-! ### Part 5: Asymmetric Two-Pass Bipartite Load Bound, K_{qR,qR} Exact Balancing & X/Y Pair Collision -/

/--
**Asymmetric Two-Pass Bipartite Multiplicative Load Bound (Optimization 7 — Subdivided BTNs & Stage II `d ≥ 1`):**
In a bipartite graph with asymmetric maximum degrees `(Δ_L, Δ_R)` (e.g., subdivided BTNs with `Δ_R = 2`,
or Stage II children at depth `d ≥ 1` with `Δ_R ≤ 2 L_{d-1} ≪ Δ_L = k`):
- Pass 1 labels the high-degree side `U` into ONLY `R = r^u` buckets (requiring `M / Δ_L ≳ R`, not `R^2`),
  certifying `L * R * S ≤ (S + d1) * M` (i.e. `L ≤ (1 + d1/S) * M / R`).
- Pass 2 labels the low-degree side `V` into `R` buckets conditioned on `U` (step `Δ_R`),
  certifying `N * R * S ≤ (S + d2) * L` (i.e. `N ≤ (1 + d2/S) * L / R`).
Combining both passes yields `N * R^2 * S^2 ≤ (S + d1) * (S + d2) * M` for EVERY pair-label class!
-/
theorem asymmetric_two_pass_load_bound (R S M L N d1 d2 : Nat)
    (hP1 : L * R * S ≤ (S + d1) * M)
    (hP2 : N * R * S ≤ (S + d2) * L) :
    N * (R * R) * (S * S) ≤ (S + d1) * (S + d2) * M := by
  have h1 : (N * R * S) * (R * S) ≤ ((S + d2) * L) * (R * S) :=
    Nat.mul_le_mul_right (R * S) hP2
  have h2 : (S + d2) * (L * R * S) ≤ (S + d2) * ((S + d1) * M) :=
    Nat.mul_le_mul_left (S + d2) hP1
  have hL_eq : (N * R * S) * (R * S) = N * (R * R) * (S * S) := by
    calc (N * R * S) * (R * S)
        = N * R * (S * (R * S)) := by rw [Nat.mul_assoc (N * R) S (R * S)]
      _ = N * R * (R * (S * S)) := by
            congr 1
            calc S * (R * S) = (S * R) * S := by rw [← Nat.mul_assoc]
              _ = (R * S) * S := by rw [Nat.mul_comm S R]
              _ = R * (S * S) := by rw [Nat.mul_assoc]
      _ = (N * (R * R)) * (S * S) := by
            calc N * R * (R * (S * S))
                = (N * R * R) * (S * S) := by rw [← Nat.mul_assoc]
              _ = (N * (R * R)) * (S * S) := by rw [Nat.mul_assoc N R R]
  have hM_eq : ((S + d2) * L) * (R * S) = (S + d2) * (L * R * S) := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
  have hR_eq : (S + d2) * ((S + d1) * M) = (S + d1) * (S + d2) * M := by
    calc (S + d2) * ((S + d1) * M)
        = ((S + d2) * (S + d1)) * M := by rw [← Nat.mul_assoc]
      _ = ((S + d1) * (S + d2)) * M := by rw [Nat.mul_comm (S + d2) (S + d1)]
  rw [hL_eq, hM_eq] at h1
  rw [hR_eq] at h2
  exact Nat.le_trans h1 h2

/--
**Deterministic `K_{qR, qR}` Exact Balancing Identity (Optimization 7 — Stage II Depth `d = 0`):**
On a near-uniform complete bipartite multigraph with `q * R` vertices on each side (`2m = q * r^u`)
and edge multiplicity at most `W` between every left-right pair, assigning `q` vertices per label
in `[R]` gives EVERY pair-label class load at most `q^2 * W`, satisfying:
  `(q^2 * W) * R^2 = (q * R)^2 * W = M_max`,
so exact balance holds as soon as `2m = q * R ≥ R = r^u` (matching `M / Δ = q * R < R^2` when `q < R`).
-/
theorem k_rr_balanced_pair_load (q R W : Nat) :
    (q * q * W) * (R * R) = (q * R) * (q * R) * W := by
  calc (q * q * W) * (R * R)
      = (q * q) * (W * (R * R)) := by rw [Nat.mul_assoc]
    _ = (q * q) * ((R * R) * W) := by rw [Nat.mul_comm W (R * R)]
    _ = ((q * q) * (R * R)) * W := by rw [← Nat.mul_assoc]
    _ = ((q * R) * (q * R)) * W := by
          congr 1
          calc (q * q) * (R * R)
              = q * (q * (R * R)) := by rw [Nat.mul_assoc]
            _ = q * ((q * R) * R) := by rw [← Nat.mul_assoc q R R]
            _ = q * (R * (q * R)) := by rw [Nat.mul_comm (q * R) R]
            _ = (q * R) * (q * R) := by rw [← Nat.mul_assoc]

/--
**Exact Pair-Collision Inequality for Homologous X/Y Boundary Packing (Cross-Audit §2):**
When `s = q * r + d` (`0 ≤ d < r`) pairs are distributed as evenly as possible across `r` symbols,
the numerator of the same-symbol pair probability satisfies:
  `r * (r * q * (q - 1) + 2 * q * d) + r * q * (r - 1) + d * (d - 1) = s * (s - 1)`,
proving `(r * q * (q - 1) + 2 * q * d) / (s * (s - 1)) ≤ 1 / r` identically for all `q, r, d`.
-/
theorem paired_xy_symbol_collision_bound (q r d : Nat) :
    r * (r * q * (q - 1) + 2 * q * d) + r * q * (r - 1) + d * (d - 1) =
    (q * r + d) * (q * r + d - 1) := by
  by_cases hq : q = 0
  · subst hq; simp
  · by_cases hr : r = 0
    · subst hr; simp
    · have hq1 : q ≥ 1 := by omega
      have hr1 : r ≥ 1 := by omega
      have hqr_pos : q * r ≥ 1 := Nat.mul_pos hq1 hr1
      have hdd : d * (d - 1) + d = d * d := by
        cases d with
        | zero => simp
        | succ d' => simp only [Nat.add_sub_cancel, Nat.mul_succ]
      have hRHS : (q * r + d) * (q * r + d - 1) + (q * r + d) = (q * r + d) * (q * r + d) := by
        have h : (q * r + d) * (q * r + d - 1) + (q * r + d) * 1 =
            (q * r + d) * ((q * r + d - 1) + 1) := (Nat.mul_add _ _ _).symm
        rw [Nat.mul_one] at h
        have h1 : q * r + d - 1 + 1 = q * r + d := by omega
        rw [h1] at h; exact h
      have hsq : (q * r + d) * (q * r + d) =
          (q * r) * (q * r) + 2 * (q * r * d) + d * d := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d (q * r)]
        omega
      have hrq1 : r * q * (r - 1) + q * r = (q * r) * r := by
        have h : (q * r) * (r - 1) + (q * r) * 1 = (q * r) * ((r - 1) + 1) :=
          (Nat.mul_add _ _ _).symm
        rw [Nat.mul_one, Nat.mul_comm q r] at h
        have h1 : r - 1 + 1 = r := by omega
        rw [h1, Nat.mul_comm r q] at h; rw [Nat.mul_comm r q]; exact h
      have hrrq : r * (r * q * (q - 1)) + (q * r) * r = (q * r) * (q * r) := by
        have h1 : r * (r * q * (q - 1)) = (q * r) * (r * (q - 1)) := by
          calc r * (r * q * (q - 1))
              = (r * q * (q - 1)) * r := by rw [Nat.mul_comm]
            _ = (q * r * (q - 1)) * r := by rw [Nat.mul_comm r q]
            _ = (q * r) * ((q - 1) * r) := by rw [Nat.mul_assoc]
            _ = (q * r) * (r * (q - 1)) := by rw [Nat.mul_comm (q - 1) r]
        have h2 : r * (q - 1) + r = q * r := by
          have : r * (q - 1) + r * 1 = r * ((q - 1) + 1) := (Nat.mul_add _ _ _).symm
          rw [Nat.mul_one] at this
          have hqeq : q - 1 + 1 = q := by omega
          rw [hqeq, Nat.mul_comm r q] at this; exact this
        rw [h1, ← Nat.mul_add, h2]
      have hmid : r * (2 * q * d) = 2 * (q * r * d) := by
        calc r * (2 * q * d) = (r * (2 * q)) * d := by rw [← Nat.mul_assoc]
          _ = ((2 * q) * r) * d := by rw [Nat.mul_comm r (2 * q)]
          _ = (2 * (q * r)) * d := by rw [Nat.mul_assoc 2 q r]
          _ = 2 * (q * r * d) := by rw [Nat.mul_assoc 2 (q * r) d]
      rw [Nat.mul_add]
      omega

end CauchyHermiteBounds
