import Target
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

private theorem maximal_packing_covers {A B : Set ℤ} (hA : A.Nonempty)
    (hB : Maximal (Hooshmand324iii.packing A) B) (x : ℤ) :
    ∃ b ∈ B, ∃ a ∈ A, ∃ a' ∈ A, x = b + (a - a') := by
  by_contra uncovered
  have extend : Hooshmand324iii.packing A (insert x B) := by
    intro b hb c hc hbc
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨a, ha, rfl⟩ ⟨a', ha', he⟩
    change a' + c = a + b at he
    have hbCases : b = x ∨ b ∈ B := Set.mem_insert_iff.mp hb
    have hcCases : c = x ∨ c ∈ B := Set.mem_insert_iff.mp hc
    rcases hbCases with hbx | hbB
    · subst b
      have hcB := hcCases.resolve_left hbc.symm
      exact uncovered ⟨c, hcB, a', ha', a, ha, by omega⟩
    · rcases hcCases with hcx | hcB
      · subst c
        exact uncovered ⟨b, hbB, a, ha, a', ha', by omega⟩
      · exact Set.disjoint_left.mp (hB.1 hbB hcB hbc) ⟨a, ha, rfl⟩ ⟨a', ha', he⟩
  obtain ⟨a, ha⟩ := hA
  exact uncovered ⟨x, hB.mem_of_prop_insert extend, a, ha, a, ha, by omega⟩

private theorem clipped_power (k t n : ℕ) :
    (k : ZMod (k ^ t)) ^ min n t = (k : ZMod (k ^ t)) ^ n := by
  by_cases hn : n ≤ t
  · rw [min_eq_left hn]
  · have zero_power : (k : ZMod (k ^ t)) ^ t = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : t ≤ n)
    rw [min_eq_right (by omega), pow_add, zero_power, zero_mul]

private theorem card_ge_modulus {k : ℕ} (hk : 0 < k) {B : Set ℤ} [Fintype B]
    (covers : ∀ x : ℤ, ∃ b ∈ B, ∃ a ∈ Hooshmand324iii.powers k,
      ∃ a' ∈ Hooshmand324iii.powers k, x = b + (a - a')) (t : ℕ) :
    k ^ t ≤ Fintype.card B * (t + 1) ^ 2 := by
  let : NeZero (k ^ t) := ⟨(pow_pos hk t).ne'⟩
  let residue (p : B × (Fin (t + 1) × Fin (t + 1))) : ZMod (k ^ t) :=
    (p.1.val : ZMod (k ^ t)) +
      ((k : ZMod (k ^ t)) ^ p.2.1.val - (k : ZMod (k ^ t)) ^ p.2.2.val)
  have onto : Function.Surjective residue := by
    intro z
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective z
    obtain ⟨b, hb, _, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := covers x
    refine ⟨⟨⟨b, hb⟩, ⟨min i t, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      ⟨min j t, Nat.lt_succ_of_le (min_le_right _ _)⟩⟩, ?_⟩
    simp only [residue, clipped_power, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast]
  simpa [pow_two] using Fintype.card_le_of_surjective residue onto

private theorem exponential_exceeds_quadratic (m k : ℕ) (hk : 1 < k) :
    ∃ t : ℕ, m * (t + 1) ^ 2 < k ^ t := by
  have hkReal : (1 : ℝ) < k := by exact_mod_cast hk
  have limit : Filter.Tendsto
      (fun n : ℕ => ((m : ℝ) * k) * (n : ℝ) ^ 2 / (k : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, mul_div_assoc] using
      (tendsto_pow_const_div_const_pow_of_one_lt 2 hkReal).const_mul ((m : ℝ) * k)
  obtain ⟨n, hsmall, hn⟩ :=
    ((limit.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).and
      (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hkPos : (0 : ℝ) < k := lt_trans zero_lt_one hkReal
  have hlt := (div_lt_iff₀ (pow_pos hkPos (t + 1))).mp hsmall
  simp only [Nat.cast_succ, one_mul, pow_succ (k : ℝ) t] at hlt
  have hlt' : (m : ℝ) * ((t : ℝ) + 1) ^ 2 < (k : ℝ) ^ t := by
    apply lt_of_mul_lt_mul_right _ hkPos.le
    simpa only [mul_right_comm] using hlt
  exact ⟨t, by exact_mod_cast hlt'⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk B hB
  have nonemptyPowers : (Hooshmand324iii.powers k).Nonempty := ⟨1, 0, pow_zero _⟩
  have covers := maximal_packing_covers nonemptyPowers hB
  have : Infinite B := by
    rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk
    · have all (x : ℤ) : x ∈ B := by
        obtain ⟨b, hb, _, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hx⟩ := covers x
        simpa only [Nat.cast_one, one_pow, sub_self, add_zero, hx] using hb
      exact Infinite.of_injective (fun x : ℤ => (⟨x, all x⟩ : B))
        (fun _ _ he => congrArg Subtype.val he)
    · refine not_finite_iff_infinite.mp ?_
      intro finiteB
      let : Fintype B := Fintype.ofFinite B
      obtain ⟨t, ht⟩ := exponential_exceeds_quadratic (Fintype.card B) k hk
      exact (not_lt_of_ge (card_ge_modulus (zero_lt_one.trans hk) covers t)) ht
  exact nonempty_equiv_of_countable
