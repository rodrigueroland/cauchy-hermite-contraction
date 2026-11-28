/-
  MajorityHomomorphism.lean — Theorem B (Majority-Homomorphism Stage II Certification
  reducing the lookup boundary width from beta = 4b to beta = (2 + 1/m)b, together with
  the exact degree-4m nonnegative integer filter range theorem).

  100% self-contained pure Lean 4 (no external dependencies, zero sorry, zero custom axioms).
-/

namespace CauchyHermiteBounds

/-- Count of indices `t ∈ [start, start + len)` where `p t = true`. -/
def countRange (p : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => countRange p start len + (if p (start + len) then 1 else 0)

theorem countRange_zero (p : Nat → Bool) (start : Nat) :
    countRange p start 0 = 0 := rfl

theorem countRange_succ (p : Nat → Bool) (start len : Nat) :
    countRange p start (len + 1) = countRange p start len + (if p (start + len) then 1 else 0) := rfl

theorem countRange_split (p : Nat → Bool) (a k l : Nat) :
    countRange p a (k + l) = countRange p a k + countRange p (a + k) l := by
  induction l with
  | zero => simp [countRange]
  | succ m ih =>
    have heq : k + (m + 1) = (k + m) + 1 := by omega
    rw [heq, countRange_succ, ih, countRange_succ]
    have hidx : a + (k + m) = (a + k) + m := by omega
    rw [hidx]; omega

theorem countRange_congr {p q : Nat → Bool} {a len : Nat}
    (h : ∀ i < len, p (a + i) = q (a + i)) :
    countRange p a len = countRange q a len := by
  induction len with
  | zero => rfl
  | succ m ih =>
    rw [countRange_succ, countRange_succ,
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h m (Nat.lt_succ_self m)]

theorem countRange_congr_shift {p q : Nat → Bool} {a b len : Nat}
    (h : ∀ i < len, p (a + i) = q (b + i)) :
    countRange p a len = countRange q b len := by
  induction len with
  | zero => rfl
  | succ m ih =>
    rw [countRange_succ, countRange_succ,
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h m (Nat.lt_succ_self m)]

theorem countRange_le_len (p : Nat → Bool) (a len : Nat) :
    countRange p a len ≤ len := by
  induction len with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    rw [countRange_succ]
    cases p (a + m) <;> simp <;> omega

theorem countRange_or_le (p q : Nat → Bool) (a len : Nat) :
    countRange (fun t => p t || q t) a len ≤ countRange p a len + countRange q a len := by
  induction len with
  | zero => simp [countRange]
  | succ m ih =>
    rw [countRange_succ, countRange_succ, countRange_succ]
    cases p (a + m) <;> cases q (a + m) <;> simp <;> omega

theorem countRange_mono {p q : Nat → Bool} {a len : Nat}
    (h : ∀ i < len, p (a + i) = true → q (a + i) = true) :
    countRange p a len ≤ countRange q a len := by
  induction len with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    rw [countRange_succ, countRange_succ]
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hm := h m (Nat.lt_succ_self m)
    cases hp : p (a + m)
    · cases q (a + m) <;> simp <;> omega
    · rw [hm hp]; simp; omega

/-- If strictly fewer than `len` indices satisfy `p`, then some index `t < len` has `p t = false`. -/
theorem exists_false_of_countRange_lt {p : Nat → Bool} {len : Nat}
    (h : countRange p 0 len < len) : ∃ t < len, p t = false := by
  induction len with
  | zero => omega
  | succ m ih =>
    rw [countRange_succ, Nat.zero_add] at h
    cases hpm : p m
    · exact ⟨m, Nat.lt_succ_self m, hpm⟩
    · simp [hpm] at h
      obtain ⟨t, ht, hpt⟩ := ih (by omega)
      exact ⟨t, Nat.lt_succ_of_lt ht, hpt⟩

/-- Exact shift invariance of counting modulo `M` (proved by splitting `[0, M)` at `M - s`). -/
theorem countRange_shift_mod (M s : Nat) (hM : M > 0) (p : Nat → Bool)
    (_hper : ∀ t, p (t % M) = p t) :
    countRange (fun t => p ((t + s) % M)) 0 M = countRange p 0 M := by
  let s' := s % M
  have hs' : s' < M := Nat.mod_lt s hM
  have hmod_eq : ∀ t, (t + s) % M = (t + s') % M := by
    intro t
    rw [Nat.add_mod, Nat.add_mod t s' M, Nat.mod_mod]
  have hcongr0 : countRange (fun t => p ((t + s) % M)) 0 M =
      countRange (fun t => p ((t + s') % M)) 0 M := by
    apply countRange_congr
    intro i _; simp only [Nat.zero_add, hmod_eq]
  rw [hcongr0]
  have hM_split1 : M = (M - s') + s' := by omega
  have hM_split2 : M = s' + (M - s') := by omega
  have hlhs_split :
      countRange (fun t => p ((t + s') % M)) 0 M =
      countRange (fun t => p ((t + s') % M)) 0 (M - s') +
      countRange (fun t => p ((t + s') % M)) (0 + (M - s')) s' := by
    have h := countRange_split (fun t => p ((t + s') % M)) 0 (M - s') s'
    rw [← hM_split1] at h
    exact h
  have hrhs_split :
      countRange p 0 M = countRange p 0 s' + countRange p (0 + s') (M - s') := by
    have h := countRange_split p 0 s' (M - s')
    rw [← hM_split2] at h
    exact h
  have hpart1 :
      countRange (fun t => p ((t + s') % M)) 0 (M - s') = countRange p (0 + s') (M - s') := by
    apply countRange_congr_shift
    intro i hi
    simp only [Nat.zero_add]
    have hlt : i + s' < M := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.add_comm]
  have hpart2 :
      countRange (fun t => p ((t + s') % M)) (0 + (M - s')) s' = countRange p 0 s' := by
    apply countRange_congr_shift
    intro i hi
    simp only [Nat.zero_add]
    have heq : ((M - s') + i + s') % M = i := by
      have : (M - s') + i + s' = i + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [heq]
  rw [hlhs_split, hrhs_split, hpart1, hpart2]
  omega

/-! ### Modular Arithmetic Helpers on `Nat` Modulo `M > 0` -/

def modSub (M a b : Nat) : Nat := (a % M + (M - b % M)) % M

theorem modSub_add_cancel {M : Nat} (hM : M > 0) (a b c : Nat) :
    (modSub M b a + modSub M c b) % M = modSub M c a := by
  unfold modSub
  have ha : a % M < M := Nat.mod_lt a hM
  have hb : b % M < M := Nat.mod_lt b hM
  have hc : c % M < M := Nat.mod_lt c hM
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  have hrearr : (b % M + (M - a % M)) + (c % M + (M - b % M)) =
      (c % M + (M - a % M)) + M := by omega
  rw [hrearr, Nat.add_mod_right]

theorem modSub_eq_zero_iff {M : Nat} (hM : M > 0) (a b : Nat) :
    modSub M a b = 0 ↔ a % M = b % M := by
  unfold modSub
  have ha : a % M < M := Nat.mod_lt a hM
  have hb : b % M < M := Nat.mod_lt b hM
  constructor
  · intro h
    by_cases hle : a % M < b % M
    · have hlt : a % M + (M - b % M) < M := by omega
      rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have hge : a % M + (M - b % M) = (a % M - b % M) + M := by omega
      rw [hge, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      omega
  · intro h
    rw [h]
    have : b % M + (M - b % M) = M := by omega
    rw [this, Nat.mod_self]

theorem modSub_mod_left {M : Nat} (a b : Nat) : modSub M (a % M) b = modSub M a b := by
  unfold modSub; rw [Nat.mod_mod]

theorem modSub_mod_right {M : Nat} (a b : Nat) : modSub M a (b % M) = modSub M a b := by
  unfold modSub; rw [Nat.mod_mod]

/-! ### Walk Union Bound and Majority-Difference Homomorphism Theorem -/

/-- A walk starting at `t` with steps `l : List Nat` is bad if `t` or any cumulative partial sum
    lands in `badD` (modulo `M`). -/
def walkBad (M : Nat) (badD : Nat → Bool) : List Nat → Nat → Bool
  | [], t => badD (t % M)
  | z :: zs, t => badD (t % M) || walkBad M badD zs ((t + z) % M)

theorem walkBad_periodic (M : Nat) (badD : Nat → Bool) (steps : List Nat) :
    ∀ t, walkBad M badD steps (t % M) = walkBad M badD steps t := by
  induction steps with
  | nil => intro t; simp [walkBad]
  | cons z zs ih =>
    intro t
    simp only [walkBad, Nat.mod_mod]
    have hadd : (t % M + z) % M = (t + z) % M := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hadd]

/-- Union bound along a walk of length `steps.length`:
    at most `(steps.length + 1) * |badD|` starting points `t < M` hit `badD`. -/
theorem countRange_walkBad_le (M : Nat) (hM : M > 0) (badD : Nat → Bool)
    (hper : ∀ t, badD (t % M) = badD t) (steps : List Nat) :
    countRange (walkBad M badD steps) 0 M ≤ (steps.length + 1) * countRange badD 0 M := by
  induction steps with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
    have hcongr : countRange (walkBad M badD []) 0 M = countRange badD 0 M := by
      apply countRange_congr
      intro i _; simp [walkBad, hper]
    rw [hcongr]
    exact Nat.le_refl _
  | cons z zs ih =>
    have h1 : countRange (walkBad M badD (z :: zs)) 0 M ≤
        countRange (fun t => badD (t % M)) 0 M +
        countRange (fun t => walkBad M badD zs ((t + z) % M)) 0 M := by
      exact countRange_or_le (fun t => badD (t % M)) (fun t => walkBad M badD zs ((t + z) % M)) 0 M
    have h2 : countRange (fun t => badD (t % M)) 0 M = countRange badD 0 M := by
      apply countRange_congr; intro i _; simp [hper]
    have h3 : countRange (fun t => walkBad M badD zs ((t + z) % M)) 0 M =
        countRange (walkBad M badD zs) 0 M :=
      countRange_shift_mod M z hM (walkBad M badD zs) (walkBad_periodic M badD zs)
    rw [h2, h3] at h1
    simp only [List.length_cons]
    have hmul : (zs.length + 1 + 1) * countRange badD 0 M =
        countRange badD 0 M + (zs.length + 1) * countRange badD 0 M := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega

/-- Telescoping of `D(t + sum steps) - D(t)` along a good walk where every step `z` satisfies
    the shift identity `D(t + z) - D(t) ≡ delta_z (mod M)`. -/
theorem walk_telescoping (M : Nat) (hM : M > 0) (badD : Nat → Bool)
    (D : Nat → Nat) (stepDelta : Nat → Nat)
    (hstep : ∀ z t, badD (t % M) = false → badD ((t + z) % M) = false →
      modSub M (D ((t + z) % M)) (D (t % M)) = stepDelta z % M) :
    ∀ (steps : List Nat) (t : Nat),
      walkBad M badD steps t = false →
      modSub M (D ((t + steps.sum) % M)) (D (t % M)) = (steps.map stepDelta).sum % M := by
  intro steps
  induction steps with
  | nil =>
    intro t _
    simp only [List.sum_nil, Nat.add_zero, List.map_nil, Nat.zero_mod]
    exact (modSub_eq_zero_iff hM _ _).mpr rfl
  | cons z zs ih =>
    intro t hgood
    simp only [walkBad, Bool.or_eq_false_iff] at hgood
    obtain ⟨hbad_t, hbad_rest⟩ := hgood
    have hbad_tz : badD ((t + z) % M) = false := by
      cases zs with
      | nil => simpa [walkBad, Nat.mod_mod] using hbad_rest
      | cons w ws =>
        simp only [walkBad, Bool.or_eq_false_iff, Nat.mod_mod] at hbad_rest
        exact hbad_rest.1
    have hfirst := hstep z t hbad_t hbad_tz
    have hrest := ih ((t + z) % M) hbad_rest
    have hsum_idx : ((t + z) % M + zs.sum) % M = (t + (z :: zs).sum) % M := by
      simp only [List.sum_cons]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [hsum_idx, Nat.mod_mod] at hrest
    have htel := modSub_add_cancel hM (D (t % M)) (D ((t + z) % M)) (D ((t + (z :: zs).sum) % M))
    rw [hfirst, hrest] at htel
    rw [← htel]
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

/--
**Theorem B (Part 1 — Majority-Difference Homomorphism Theorem):**
Suppose for every shift `s < M`, there is a bad set `badShift s` of size `< M / 3`
(specifically `3 * countRange (badShift s) 0 M < M`) such that outside `badShift s`,
`D(t + s) - D(t) ≡ c s (mod M)`.
Then `c` is an **exact group homomorphism** on `ℤ/Mℤ`:
  `∀ s1 s2, c ((s1 + s2) % M) % M = (c (s1 % M) + c (s2 % M)) % M`.
-/
theorem majority_difference_homomorphism
    (M : Nat) (hM : M > 0) (D c : Nat → Nat)
    (badShift : Nat → Nat → Bool)
    (hper : ∀ s t, badShift s (t % M) = badShift s t)
    (hsmall : ∀ s, 3 * countRange (badShift s) 0 M < M)
    (hval : ∀ s t, badShift s t = false → modSub M (D ((t + s) % M)) (D (t % M)) = c (s % M) % M) :
    ∀ s1 s2, c ((s1 + s2) % M) % M = (c (s1 % M) + c (s2 % M)) % M := by
  intro s1 s2
  -- Define combined bad indicator for the triple intersection:
  -- t ∈ G_{s1} ∩ (G_{s2} - s1) ∩ G_{s1 + s2}
  let p1 : Nat → Bool := fun t => badShift s1 t
  let p2 : Nat → Bool := fun t => badShift s2 ((t + s1) % M)
  let p3 : Nat → Bool := fun t => badShift (s1 + s2) t
  let pall : Nat → Bool := fun t => (p1 t || p2 t) || p3 t
  have h12 : countRange (fun t => p1 t || p2 t) 0 M ≤ countRange p1 0 M + countRange p2 0 M :=
    countRange_or_le p1 p2 0 M
  have h123 : countRange pall 0 M ≤ countRange (fun t => p1 t || p2 t) 0 M + countRange p3 0 M :=
    countRange_or_le (fun t => p1 t || p2 t) p3 0 M
  have hp2 : countRange p2 0 M = countRange (badShift s2) 0 M :=
    countRange_shift_mod M s1 hM (badShift s2) (hper s2)
  have hlt : countRange pall 0 M < M := by
    have hs1 := hsmall s1
    have hs2 := hsmall s2
    have hs3 := hsmall (s1 + s2)
    have hp1 : countRange p1 0 M = countRange (badShift s1) 0 M := rfl
    have hp3 : countRange p3 0 M = countRange (badShift (s1 + s2)) 0 M := rfl
    have hpall : countRange pall 0 M = countRange (fun t => (p1 t || p2 t) || p3 t) 0 M := rfl
    omega
  obtain ⟨t, _, ht⟩ := exists_false_of_countRange_lt hlt
  simp only [pall, Bool.or_eq_false_iff] at ht
  obtain ⟨⟨ht1, ht2⟩, ht3⟩ := ht
  have hv1 := hval s1 t ht1
  have hv2 := hval s2 ((t + s1) % M) ht2
  have hv3 := hval (s1 + s2) t ht3
  have hidx : ((t + s1) % M + s2) % M = (t + (s1 + s2)) % M := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  rw [hidx, Nat.mod_mod] at hv2
  have htel := modSub_add_cancel hM (D (t % M)) (D ((t + s1) % M)) (D ((t + (s1 + s2)) % M))
  rw [hv1, hv2, hv3] at htel
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod] at htel
  exact htel.symm

/-- Any group homomorphism `c : ℤ/Mℤ → ℤ/Mℤ` satisfying `c 1 ≡ 0 (mod M)` vanishes identically. -/
theorem hom_vanishes_of_one
    (M : Nat) (hM : M > 0) (c : Nat → Nat)
    (hhom : ∀ s1 s2, c ((s1 + s2) % M) % M = (c (s1 % M) + c (s2 % M)) % M)
    (hone : c (1 % M) % M = 0) :
    ∀ s, c (s % M) % M = 0 := by
  intro s
  induction s with
  | zero =>
    have h0 := hhom 0 0
    simp only [Nat.add_zero, Nat.zero_mod] at h0
    have hlt : c 0 % M < M := Nat.mod_lt _ hM
    -- (x + x) % M = x with x < M implies x = 0!
    by_cases hx : c 0 % M = 0
    · exact hx
    · have h2 : (c 0 % M + c 0 % M) % M = c 0 % M := by
        rw [← Nat.add_mod]; exact h0.symm
      by_cases hlt2 : c 0 % M + c 0 % M < M
      · rw [Nat.mod_eq_of_lt hlt2] at h2; omega
      · have heq : c 0 % M + c 0 % M = (c 0 % M + c 0 % M - M) + M := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
        omega
  | succ k ih =>
    have hstep := hhom k 1
    rw [hstep, Nat.add_mod, ih, hone]
    simp

/--
**Theorem B (Part 2 — Full Stage II Majority-Homomorphism Certification, `β = 2b`):**
Let `M ≥ 1`, `m ≥ 1`, and let `badD : Nat → Bool` mark the complement `S_D^c` of the Stage I
`m`-fold sumset `D = F_1 + ... + F_m` with density `(6*m + 4) * |S_D^c| ≤ M`.
Suppose `D(t) := f([t]P) - t (mod M)` (well-defined on `S_D` via `Z = O`) satisfies:
1. Every shift `s < M` has a `2m`-step decomposition `decomp s` (list of length `2*m` of
   factor-base elements whose true logs `λ` sum to `s mod M`).
2. For every factor-base element `Z` (with true log `λ Z` and candidate label `y Z`),
   all `(2m + 1)`-term shift relations `val(Y) = val(X) + Z` hold on `S_D`:
     `t ∈ S_D ∧ (t + λ Z) ∈ S_D → D(t + λ Z) - D(t) ≡ y Z - λ Z (mod M)`.
3. For the generator `Z = P` (`λ = 1, y = 1`), `t ∈ S_D ∧ (t + 1) ∈ S_D → D(t + 1) - D(t) ≡ 0`.

Then **for EVERY factor-base element `Z`, `y Z ≡ λ Z (mod M)`**!
-/
theorem theoremB_majority_homomorphism_certification
    {Idx : Type}
    (M m : Nat) (hM : M > 0) (hm : m ≥ 1)
    (badD : Nat → Bool) (hper : ∀ t, badD (t % M) = badD t)
    (hdense : (6 * m + 4) * countRange badD 0 M ≤ M)
    (D : Nat → Nat)
    (lam y : Idx → Nat)
    (decomp : Nat → List Idx)
    (hdecomp_len : ∀ s, (decomp s).length = 2 * m)
    (hdecomp_sum : ∀ s, ((decomp s).map lam).sum % M = s % M)
    (hshift_U : ∀ (Z : Idx) (t : Nat),
      badD (t % M) = false → badD ((t + lam Z) % M) = false →
      modSub M (D ((t + lam Z) % M)) (D (t % M)) = modSub M (y Z) (lam Z))
    (hshift_P : ∀ t,
      badD (t % M) = false → badD ((t + 1) % M) = false →
      modSub M (D ((t + 1) % M)) (D (t % M)) = 0) :
    ∀ Z : Idx, y Z % M = lam Z % M := by
  -- Define `c s` as the telescoping error sum along `decomp (s % M)`
  let c : Nat → Nat := fun s => ((decomp (s % M)).map (fun Z => modSub M (y Z) (lam Z))).sum % M
  let badShift : Nat → Nat → Bool := fun s t => walkBad M badD ((decomp (s % M)).map lam) t
  -- Note: `walk_telescoping` needs a stepDelta function on `Nat`; instead prove telescoping
  -- directly on `List Idx`!
  have htel_idx : ∀ (zs : List Idx) (t : Nat),
      walkBad M badD (zs.map lam) t = false →
      modSub M (D ((t + (zs.map lam).sum) % M)) (D (t % M)) =
      (zs.map (fun Z => modSub M (y Z) (lam Z))).sum % M := by
    intro zs
    induction zs with
    | nil =>
      intro t _
      simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.zero_mod]
      exact (modSub_eq_zero_iff hM _ _).mpr rfl
    | cons z zs ih =>
      intro t hgood
      simp only [List.map_cons, walkBad, Bool.or_eq_false_iff] at hgood
      obtain ⟨hbt, hbrest⟩ := hgood
      have hbtz : badD ((t + lam z) % M) = false := by
        cases zs with
        | nil => simpa [List.map_nil, walkBad, Nat.mod_mod] using hbrest
        | cons w ws =>
          simp only [List.map_cons, walkBad, Bool.or_eq_false_iff, Nat.mod_mod] at hbrest
          exact hbrest.1
      have h1 := hshift_U z t hbt hbtz
      have h2 := ih ((t + lam z) % M) hbrest
      have hidx : ((t + lam z) % M + (zs.map lam).sum) % M = (t + ((z :: zs).map lam).sum) % M := by
        simp only [List.map_cons, List.sum_cons]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hidx, Nat.mod_mod] at h2
      have hcan := modSub_add_cancel hM (D (t % M)) (D ((t + lam z) % M)) (D ((t + ((z :: zs).map lam).sum) % M))
      rw [h1, h2] at hcan
      rw [← hcan]
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  -- Verify hypotheses of `majority_difference_homomorphism`:
  have hbad_small : ∀ s, 3 * countRange (badShift s) 0 M < M := by
    intro s
    have hwb : countRange (badShift s) 0 M ≤ (2 * m + 1) * countRange badD 0 M := by
      have := countRange_walkBad_le M hM badD hper ((decomp (s % M)).map lam)
      rw [List.length_map, hdecomp_len (s % M)] at this
      exact this
    by_cases h0 : countRange badD 0 M = 0
    · rw [h0, Nat.mul_zero] at hwb; omega
    · have h3eq : 3 * ((2 * m + 1) * countRange badD 0 M) = (6 * m + 3) * countRange badD 0 M := by
        rw [← Nat.mul_assoc]; congr 1; omega
      have hstrict : (6 * m + 3) * countRange badD 0 M < (6 * m + 4) * countRange badD 0 M := by
        have h1 : (6 * m + 4) * countRange badD 0 M = (6 * m + 3) * countRange badD 0 M + countRange badD 0 M := by
          have : 6 * m + 4 = (6 * m + 3) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        omega
      omega
  have hval : ∀ s t, badShift s t = false →
      modSub M (D ((t + s) % M)) (D (t % M)) = c (s % M) % M := by
    intro s t ht
    have h := htel_idx (decomp (s % M)) t ht
    have hsum : (t + ((decomp (s % M)).map lam).sum) % M = (t + s) % M := by
      rw [Nat.add_mod, hdecomp_sum (s % M), Nat.mod_mod, ← Nat.add_mod]
    rw [hsum] at h
    simpa [c, Nat.mod_mod] using h
  have hhom := majority_difference_homomorphism M hM D c badShift
    (fun s => walkBad_periodic M badD _) hbad_small hval
  -- Helper for triple bad bound with `(2*m + 1) + 1 + 1 = 2*m + 3 < 6*m + 4`
  have htriple_lt : ∀ (s : Nat),
      countRange (fun t => (badShift s t || badD t) || badD ((t + s) % M)) 0 M < M := by
    intro s
    have h12 := countRange_or_le (badShift s) badD 0 M
    have h123 := countRange_or_le (fun t => badShift s t || badD t) (fun t => badD ((t + s) % M)) 0 M
    have hq3 : countRange (fun t => badD ((t + s) % M)) 0 M = countRange badD 0 M :=
      countRange_shift_mod M s hM badD hper
    have hq1 : countRange (badShift s) 0 M ≤ (2 * m + 1) * countRange badD 0 M := by
      have := countRange_walkBad_le M hM badD hper ((decomp (s % M)).map lam)
      rw [List.length_map, hdecomp_len] at this; exact this
    by_cases h0 : countRange badD 0 M = 0
    · rw [h0, Nat.mul_zero] at hq1; rw [h0] at hq3; omega
    · let B := countRange badD 0 M
      have hBpos : B > 0 := by omega
      have hsum_le : (2 * m + 1) * B + B + B = (2 * m + 3) * B := by
        have hstep : 2 * m + 3 = (2 * m + 1) + 2 := by omega
        calc (2 * m + 1) * B + B + B
            = (2 * m + 1) * B + 2 * B := by omega
          _ = ((2 * m + 1) + 2) * B := (Nat.add_mul (2 * m + 1) 2 B).symm
          _ = (2 * m + 3) * B := by rw [← hstep]
      have hlt2 : (2 * m + 3) * B < (6 * m + 4) * B :=
        Nat.mul_lt_mul_of_pos_right (by omega) hBpos
      change countRange (badShift s) 0 M ≤ (2 * m + 1) * B at hq1
      change countRange (fun t => badD ((t + s) % M)) 0 M = B at hq3
      change (6 * m + 4) * B ≤ M at hdense
      have h12' : countRange (fun t => badShift s t || badD t) 0 M ≤ countRange (badShift s) 0 M + B := h12
      omega
  -- Show `c (1 % M) % M = 0` by intersecting `G_1`, `S_D`, and `S_D - 1`
  have hone : c (1 % M) % M = 0 := by
    obtain ⟨t, _, ht⟩ := exists_false_of_countRange_lt (htriple_lt 1)
    simp only [Bool.or_eq_false_iff] at ht
    obtain ⟨⟨ht1, ht2⟩, ht3⟩ := ht
    have hv1 := hval 1 t ht1
    have hp := hshift_P t (by rw [hper]; exact ht2) ht3
    rw [hp] at hv1
    exact hv1.symm
  -- Hence `c (s % M) % M = 0` for all `s`!
  have hczero := hom_vanishes_of_one M hM c hhom hone
  -- Finally, for ANY `Z : Idx`, intersect `G_{lam Z}`, `S_D`, and `S_D - lam Z`
  intro Z
  let s := lam Z
  obtain ⟨t, _, ht⟩ := exists_false_of_countRange_lt (htriple_lt s)
  simp only [Bool.or_eq_false_iff] at ht
  obtain ⟨⟨ht1, ht2⟩, ht3⟩ := ht
  have hv1 := hval s t ht1
  have hu := hshift_U Z t (by rw [hper]; exact ht2) ht3
  rw [hczero s] at hv1
  rw [hu] at hv1
  exact (modSub_eq_zero_iff hM (y Z) (lam Z)).mp hv1

/-! ### Theorem B (Part 3 — Exact Degree-`4m` Nonnegative Filter Polynomial `Q`) -/

theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg (by omega) (by omega)

/-- Exact nonnegative filter polynomial of degree `4m` (half of LZR's `8m + 2`):
    `Qfilt m M d = ∏_{k=0}^{2m-1} (d - (k - m) * M)^2`. -/
def QfiltAux (m M : Nat) (d : Int) : Nat → Int
  | 0 => 1
  | n + 1 =>
    let j : Int := (n : Int) - (m : Int)
    let factor : Int := d - j * (M : Int)
    QfiltAux m M d n * (factor * factor)

def Qfilt (m M : Nat) (d : Int) : Int :=
  QfiltAux m M d (2 * m)

theorem QfiltAux_nonneg (m M : Nat) (d : Int) (n : Nat) :
    0 ≤ QfiltAux m M d n := by
  induction n with
  | zero => simp [QfiltAux]
  | succ k ih =>
    simp only [QfiltAux]
    exact Int.mul_nonneg ih (int_mul_self_nonneg _)

theorem Qfilt_nonneg (m M : Nat) (d : Int) : 0 ≤ Qfilt m M d :=
  QfiltAux_nonneg m M d (2 * m)

theorem QfiltAux_eq_zero_iff (m M : Nat) (d : Int) (n : Nat) :
    QfiltAux m M d n = 0 ↔ ∃ k < n, d = ((k : Int) - (m : Int)) * (M : Int) := by
  induction n with
  | zero => simp [QfiltAux]
  | succ r ih =>
    simp only [QfiltAux, Int.mul_eq_zero]
    constructor
    · intro h
      rcases h with h1 | h2
      · obtain ⟨k, hk, heq⟩ := ih.mp h1
        exact ⟨k, Nat.lt_succ_of_lt hk, heq⟩
      · have hfac : d - ((r : Int) - (m : Int)) * (M : Int) = 0 := by
          rcases h2 with h | h <;> exact h
        exact ⟨r, Nat.lt_succ_self r, by omega⟩
    · rintro ⟨k, hk, heq⟩
      by_cases hkr : k < r
      · exact Or.inl (ih.mpr ⟨k, hkr, heq⟩)
      · have hkeq : k = r := by omega
        subst hkeq
        exact Or.inr (Or.inl (by omega))

/--
**Theorem B (Part 3 — Exact Range & Soundness of the Degree-`4m` Filter Polynomial):**
For `m ≥ 1`, `M ≥ 2`, and any `d ∈ [-(m+1)*(M-1), m*(M-1)]` (the exact range of
`Λ_y(Y) - Λ_y(X) - y_Z`), `Qfilt m M d ≥ 0` everywhere and `Qfilt m M d = 0 ↔ (M : Int) ∣ d`.
-/
theorem theoremB_filter_soundness (m M : Nat) (hm : m ≥ 1) (hM : M ≥ 2) (d : Int)
    (hlo : -((m : Int) + 1) * ((M : Int) - 1) ≤ d)
    (hhi : d ≤ (m : Int) * ((M : Int) - 1)) :
    Qfilt m M d = 0 ↔ (M : Int) ∣ d := by
  unfold Qfilt
  rw [QfiltAux_eq_zero_iff]
  constructor
  · rintro ⟨k, _, heq⟩
    exact ⟨(k : Int) - (m : Int), by rw [heq, Int.mul_comm]⟩
  · rintro ⟨q, hq⟩
    -- From hlo, hhi, and d = M * q, deduce -m ≤ q ≤ m - 1!
    have hMpos : (M : Int) > 0 := by omega
    have hq_lo : -(m : Int) ≤ q := by
      -- If q ≤ -(m + 1), then M * q ≤ -M * (m + 1) < -(m + 1) * (M - 1) ≤ d, contradiction!
      by_cases h : -(m : Int) ≤ q
      · exact h
      · have hqle : q ≤ -((m : Int) + 1) := by omega
        have hmul : (M : Int) * q ≤ (M : Int) * (-((m : Int) + 1)) :=
          Int.mul_le_mul_of_nonneg_left hqle (by omega)
        have hlt : (M : Int) * (-((m : Int) + 1)) < -((m : Int) + 1) * ((M : Int) - 1) := by
          have : -((m : Int) + 1) * ((M : Int) - 1) - (M : Int) * (-((m : Int) + 1)) = (m : Int) + 1 := by
            rw [Int.mul_sub, Int.mul_one, Int.mul_comm (M : Int)]; omega
          omega
        omega
    have hq_hi : q ≤ (m : Int) - 1 := by
      by_cases h : q ≤ (m : Int) - 1
      · exact h
      · have hqge : (m : Int) ≤ q := by omega
        have hmul : (M : Int) * (m : Int) ≤ (M : Int) * q :=
          Int.mul_le_mul_of_nonneg_left hqge (by omega)
        have hlt : (m : Int) * ((M : Int) - 1) < (M : Int) * (m : Int) := by
          have : (M : Int) * (m : Int) - (m : Int) * ((M : Int) - 1) = (m : Int) := by
            rw [Int.mul_sub, Int.mul_one, Int.mul_comm (M : Int)]; omega
          omega
        omega
    refine ⟨(q + (m : Int)).toNat, ?_, ?_⟩
    · omega
    · have htoNat : ((q + (m : Int)).toNat : Int) = q + (m : Int) := by omega
      rw [htoNat]
      have : q + (m : Int) - (m : Int) = q := by omega
      rw [this, Int.mul_comm]; exact hq

end CauchyHermiteBounds
