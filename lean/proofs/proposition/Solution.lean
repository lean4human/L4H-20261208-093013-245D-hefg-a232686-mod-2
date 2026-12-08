-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S1.Recurrence.Residue.HannaA232686Congruences
import D5.S1.Recurrence.Invariants.PowerSeriesNormalizedContraction
import D5.S1.Recurrence.Invariants.UnitReversionSquareParity

open PowerSeries
open D5.S1.Recurrence.Invariants.UnitReversionSquareParity
open D5.S1.Recurrence.Residue.IntegralEGFComposition

private noncomputable def hannaA232686Step (A : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun
    | 0 => 1
    | n + 1 => coeff n ((A.subst (X * derivative (R := ℚ) A)) ^ 2) / (n + 1)

private theorem hannaA232686_fixed_iff (A : PowerSeries ℚ) :
    A = hannaA232686Step A ↔ hannaA232686IsGF A := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [h]
      simp [hannaA232686Step]
    · ext n
      have hcoeff := congrArg (coeff (n + 1)) h
      have hn : (n + 1 : ℚ) ≠ 0 := by positivity
      simp only [hannaA232686Step, coeff_mk] at hcoeff
      rw [coeff_derivative, hcoeff, div_mul_cancel₀ _ hn]
  · rintro ⟨hzero, heq⟩
    ext n
    cases n with
    | zero => simpa [hannaA232686Step, coeff_zero_eq_constantCoeff] using hzero
    | succ n =>
      simp only [hannaA232686Step, coeff_mk]
      apply (eq_div_iff (by positivity)).2
      simpa only [coeff_derivative, Nat.cast_succ] using congrArg (coeff n) heq

private theorem hannaA232686_step_agree {d : ℕ} {A B : PowerSeries ℚ}
    (h : Agree d A B) : Agree (d + 1) (hannaA232686Step A) (hannaA232686Step B) := by
  let u := X * derivative (R := ℚ) A
  let v := X * derivative (R := ℚ) B
  have hu : constantCoeff u = 0 := by simp [u]
  have hv : constantCoeff v = 0 := by simp [v]
  have huv : Agree d u v := by
    intro n hn
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, hu, hv]
    | succ n => simpa [u, v, coeff_derivative] using
        congrArg (fun q : ℚ => q * ((n : ℚ) + 1)) (h (n + 1) hn)
  have houter : Agree d (A.subst v) (B.subst v) := by
    apply (agree_iff _ _ _).mpr
    obtain ⟨C, hC⟩ := (agree_iff _ _ _).mp h
    have hs := HasSubst.of_constantCoeff_zero hv
    have heq := congrArg (fun F : PowerSeries ℚ => F.subst v) hC
    rw [subst_sub hs, subst_mul hs, subst_pow hs, subst_X hs] at heq
    rw [heq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hv) d) _
  have hin := subst_inner_agree huv A hu hv
  have hsub : Agree d (A.subst u) (B.subst v) :=
    fun n hn => (hin n hn).trans (houter n hn)
  intro n hn
  cases n with
  | zero => simp [hannaA232686Step]
  | succ n =>
    simp only [hannaA232686Step, coeff_mk]
    exact congrArg (fun q : ℚ => q / (n + 1)) (agree_pow hsub 2 n (by omega))

private theorem hannaA232686_unique : ∃! A : PowerSeries ℚ, hannaA232686IsGF A := by
  obtain ⟨A, _, hfixed, hunique⟩ :=
    D5.S1.Recurrence.Invariants.PowerSeriesNormalizedContraction.exists_unique_fixed
      hannaA232686Step (by intro B _; simp [hannaA232686Step])
      (by intro d B C _ _ _ h; exact hannaA232686_step_agree h)
  refine ⟨A, (hannaA232686_fixed_iff A).mp hfixed, ?_⟩
  intro B hB
  exact hunique B hB.1 ((hannaA232686_fixed_iff B).mpr hB)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨hannaA232686_unique, ?_⟩
  intro A hA
  obtain ⟨a, hcoeff, hparity, _⟩ :=
    D5.S1.Recurrence.Residue.HannaA232686Congruences.result A hA
  exact ⟨a, fun n => by simpa only [eCoeff] using hcoeff n, hparity⟩
