import DimensionalUnification.S2_SecondFoldPrimes

/-!
# Chapter 3: Dimensionality Thermodynamics

Connecting dimensional expansion and collapse directly to Landauer's heat bound:

1. **Landauer erasure floor (`landauer_m_bit_erasure`):** collapsing an `m`-bit uniform state to
   a point mass pays at least `m · k_B T ln 2`.
2. **Reversible expansion is erasure-free (`reversible_bijection_zero_entropy_change`):**
   transporting a state along any bijection `U : Ω ≃ Ω` preserves Shannon entropy identically
   (`ΔH = 0`, zero minimum Landauer cost).
3. **Thermodynamic incentive for expansion + minimal collapse
   (`thermodynamic_incentive_for_reversible_expansion`):** for `b < m`, collapsing only a `b`-bit
   anchor and carrying the remaining `m - b` bits reversibly saves strictly positive Landauer heat
   `(m - b) · k_B T ln 2 > 0`.
4. **Anchor-reset upkeep rate (`anchor_upkeep_rate_per_tick_ge`):** a pattern circling on a
   reversible bijection loses zero distinctions, while resetting its `b`-bit anchor `R > 0` times
   requires average heat dissipation `≥ b · k_B T ln 2` per tick.

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DimensionalUnification.S3

open DimensionalUnification.S0 DimensionalUnification.S2
open scoped BigOperators

/-- A thermal bath at positive energy scale `kT = k_B T > 0`. -/
structure ThermalBath where
  kT : ℝ
  hkT : 0 < kT

/-- A thermodynamic process over finite state space `Ω` obeying the second law
`k_B T (H(initial) - H(final)) ≤ heat`. -/
structure ThermodynamicProcess (Ω : Type*) [Fintype Ω] (bath : ThermalBath) where
  initial : ProbDist Ω
  final : ProbDist Ω
  heat : ℝ
  second_law : bath.kT * (shannonEntropy initial - shannonEntropy final) ≤ heat

/-- **Landauer's `m`-bit erasure floor:** resetting an `m`-bit uniform state to a point mass
dissipates at least `m · k_B T ln 2` heat. -/
theorem landauer_m_bit_erasure {bath : ThermalBath} (m : ℕ)
    (target : Fin m → Bool)
    (proc : ThermodynamicProcess (Fin m → Bool) bath)
    (hinit : proc.initial = uniformBits m)
    (hfinal : proc.final = ProbDist.pointMass target) :
    (m : ℝ) * (bath.kT * Real.log 2) ≤ proc.heat := by
  have hlaw := proc.second_law
  rw [hinit, hfinal, uniformBits_entropy, shannonEntropy_pointMass, sub_zero] at hlaw
  linarith

/-- **Zero erasure in reversible bijective dynamics:** pushing any distribution through a
bijection `U : Ω ≃ Ω` leaves Shannon entropy strictly unchanged (`ΔH = 0`). -/
theorem reversible_bijection_zero_entropy_change {Ω : Type*} [Fintype Ω]
    (U : Ω ≃ Ω) (p : ProbDist Ω) :
    shannonEntropy (p.mapEquiv U) = shannonEntropy p := by
  unfold shannonEntropy ProbDist.mapEquiv
  simp only
  congr 1
  exact Equiv.sum_comp U.symm (fun x => p.prob x * Real.log (p.prob x))

/-- **Thermodynamic incentive for dimensional expansion + minimal collapse:**
for any `b < m` and positive bath temperature `0 < bath.kT`:
- collapsing all `m` bits pays at least `m k_B T ln 2`;
- collapsing only a `b`-bit anchor has a strictly lower floor `b k_B T ln 2`, leaving exact
  positive savings `(m - b) k_B T ln 2 > 0` for reversible expansion. -/
theorem thermodynamic_incentive_for_reversible_expansion
    {bath : ThermalBath} {b m : ℕ} (hbm : b < m)
    (targetFull : Fin m → Bool)
    (fullProc : ThermodynamicProcess (Fin m → Bool) bath)
    (hinit : fullProc.initial = uniformBits m)
    (hfinal : fullProc.final = ProbDist.pointMass targetFull) :
    (m : ℝ) * (bath.kT * Real.log 2) ≤ fullProc.heat ∧
    (b : ℝ) * (bath.kT * Real.log 2) < (m : ℝ) * (bath.kT * Real.log 2) ∧
    0 < ((m - b : ℕ) : ℝ) * (bath.kT * Real.log 2) ∧
    (b : ℝ) * (bath.kT * Real.log 2) + ((m - b : ℕ) : ℝ) * (bath.kT * Real.log 2) =
      (m : ℝ) * (bath.kT * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hunit : 0 < bath.kT * Real.log 2 := mul_pos bath.hkT hlog2
  have hfull := landauer_m_bit_erasure m targetFull fullProc hinit hfinal
  have hdiff_pos : 0 < ((m - b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hbm)
  have hsum : (b : ℝ) * (bath.kT * Real.log 2) + ((m - b : ℕ) : ℝ) * (bath.kT * Real.log 2) =
      (m : ℝ) * (bath.kT * Real.log 2) := by
    have hcast : ((b : ℝ) + ((m - b : ℕ) : ℝ)) = (m : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' hbm.le
    calc
      (b : ℝ) * (bath.kT * Real.log 2) + ((m - b : ℕ) : ℝ) * (bath.kT * Real.log 2)
          = ((b : ℝ) + ((m - b : ℕ) : ℝ)) * (bath.kT * Real.log 2) := by ring
      _ = (m : ℝ) * (bath.kT * Real.log 2) := by rw [hcast]
  have hstrict : (b : ℝ) * (bath.kT * Real.log 2) < (m : ℝ) * (bath.kT * Real.log 2) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hbm) hunit
  exact ⟨hfull, hstrict, mul_pos hdiff_pos hunit, hsum⟩

/-- **Anchor-reset upkeep rate:** circling on a reversible bijection `U : W ≃ W` loses zero
distinctions, while resetting a `b`-bit anchor `R > 0` times from uniform priors requires an
average heat dissipation of at least `b k_B T ln 2` per tick. -/
theorem anchor_upkeep_rate_per_tick_ge {W : Type*} (U : W ≃ W)
    {bath : ThermalBath} (b R : ℕ) (hR : 0 < R)
    (target : Fin R → (Fin b → Bool))
    (procs : Fin R → ThermodynamicProcess (Fin b → Bool) bath)
    (hinit : ∀ r, (procs r).initial = uniformBits b)
    (hfinal : ∀ r, (procs r).final = ProbDist.pointMass (target r)) :
    Function.Injective U ∧
    (b : ℝ) * (bath.kT * Real.log 2) ≤ (∑ r : Fin R, (procs r).heat) / (R : ℝ) := by
  refine ⟨U.injective, ?_⟩
  have hsum : (R : ℝ) * ((b : ℝ) * (bath.kT * Real.log 2)) ≤ ∑ r : Fin R, (procs r).heat := by
    calc
      (R : ℝ) * ((b : ℝ) * (bath.kT * Real.log 2))
          = ∑ _r : Fin R, ((b : ℝ) * (bath.kT * Real.log 2)) := by simp
      _ ≤ ∑ r : Fin R, (procs r).heat :=
        Finset.sum_le_sum fun r _ =>
          landauer_m_bit_erasure b (target r) (procs r) (hinit r) (hfinal r)
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  exact (le_div_iff₀ hRpos).mpr (by simpa [mul_comm] using hsum)

end DimensionalUnification.S3
