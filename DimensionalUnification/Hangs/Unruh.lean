import DimensionalUnification.Hangs.Einstein

/-!
# The temperature of a horizon

The core takes `T_U = ħκ/2π` as given. Here it follows from two statements about the vacuum near the horizon:

* its correlations depend on two events only through the interval between them, and
* "thermal along a flow" means the KMS condition (`IsThermal`): the correlations continue to imaginary times, and moving one
  event by the imaginary time `ħ/kT` exchanges the two.

`orbit` is the path of the boost that keeps its distance `ρ` from the horizon, with the boost's strength `κ`.

* `interval_orbit`: the interval between two of its points is `2ρ²(1 - cosh κ(s - t))`, which has the imaginary period `2π/κ`.
* `thermal_of_interval`: so **any** correlations that are a function of the interval are thermal along the boost at `ħκ/2π`,
  whatever the function and whatever the distance.
* `temperature_unique`: correlations that are singular on the light cone, as those of a massless field are, are thermal along
  the boost at `ħκ/2π` and at no other temperature.
* `bath_unique`: the bath used in `Hangs/Einstein.lean` is the only one at which the vacuum is thermal.
-/

namespace DimensionalUnification.Unruh

open Complex Filter Topology

noncomputable section

/-- The point `(t, x) = ρ (sinh κs, cosh κs)` of the boost's path at distance `ρ` from the horizon. -/
def orbit (ρ κ s : ℝ) : ℝ × ℝ := (ρ * Real.sinh (κ * s), ρ * Real.cosh (κ * s))

/-- The interval between two events of the plane, `-(Δt)² + (Δx)²`. -/
def interval (a b : ℝ × ℝ) : ℝ := -(a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- The interval between two points of the path, as a function of the complex difference of their parameters. -/
def sep (ρ κ : ℝ) (z : ℂ) : ℂ := 2 * (ρ : ℂ) ^ 2 * (1 - cosh (κ * z))

theorem interval_orbit (ρ κ s t : ℝ) : ((interval (orbit ρ κ s) (orbit ρ κ t) : ℝ) : ℂ) = sep ρ κ ((s : ℂ) - t) := by
  have h : interval (orbit ρ κ s) (orbit ρ κ t) = 2 * ρ ^ 2 * (1 - Real.cosh (κ * (s - t))) := by
    simp only [interval, orbit]
    rw [mul_sub κ s t, Real.cosh_sub]
    linear_combination ρ ^ 2 * Real.cosh_sq_sub_sinh_sq (κ * s) + ρ ^ 2 * Real.cosh_sq_sub_sinh_sq (κ * t)
  rw [h, sep]
  push_cast
  ring

/-- **Thermal along a flow** (the KMS condition). `G z` is the correlation of two events whose parameters differ by `z`. It
continues to the strip `-b < Im z < 0`, and there the shift by `-ib` exchanges the two events. At temperature `kT` the width of
the strip is `b = ħ/kT`. -/
structure IsThermal (G : ℂ → ℂ) (b : ℝ) : Prop where
  pos : 0 < b
  continues : ∀ z : ℂ, -b < z.im → z.im < 0 → AnalyticAt ℂ G z
  exchange : ∀ z : ℂ, -b < z.im → z.im < 0 → G (-(b * I) - z) = G z

variable {ρ κ : ℝ}

theorem sep_period (hκ : κ ≠ 0) (z : ℂ) : sep ρ κ (-(((2 * Real.pi / κ : ℝ) : ℂ) * I) - z) = sep ρ κ z := by
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ
  have h : (κ : ℂ) * (-(((2 * Real.pi / κ : ℝ) : ℂ) * I) - z) = -(κ * z + 2 * Real.pi * I) := by
    push_cast
    field_simp
    ring
  rw [sep, sep, h, cosh_neg, cosh_periodic (κ * z)]

theorem sep_eq (ρ κ : ℝ) (z : ℂ) : sep ρ κ z =
    ((2 * ρ ^ 2 * (1 - Real.cosh (κ * z.re) * Real.cos (κ * z.im)) : ℝ) : ℂ) +
      ((-(2 * ρ ^ 2 * (Real.sinh (κ * z.re) * Real.sin (κ * z.im))) : ℝ) : ℂ) * I := by
  have h : (κ : ℂ) * z = ((κ * z.re : ℝ) : ℂ) + ((κ * z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [sep, h, cosh_add, cosh_mul_I, sinh_mul_I]
  push_cast
  ring

theorem sep_re (ρ κ : ℝ) (z : ℂ) : (sep ρ κ z).re = 2 * ρ ^ 2 * (1 - Real.cosh (κ * z.re) * Real.cos (κ * z.im)) := by
  rw [sep_eq, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

theorem sep_im (ρ κ : ℝ) (z : ℂ) : (sep ρ κ z).im = -(2 * ρ ^ 2 * (Real.sinh (κ * z.re) * Real.sin (κ * z.im))) := by
  rw [sep_eq, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]

/-- Inside the strip the interval is never zero and never negative: no two events there are light-like or time-like apart. -/
theorem sep_mem_slitPlane (hρ : 0 < ρ) (hκ : 0 < κ) {z : ℂ} (h1 : -(2 * Real.pi / κ) < z.im) (h2 : z.im < 0) :
    sep ρ κ z ∈ slitPlane := by
  have hπ := Real.pi_pos
  have hy1 : -(2 * Real.pi) < κ * z.im := by
    have := mul_lt_mul_of_pos_left h1 hκ
    rwa [mul_neg, mul_div_cancel₀ _ hκ.ne'] at this
  have hy2 : κ * z.im < 0 := mul_neg_of_pos_of_neg hκ h2
  rw [mem_slitPlane_iff, sep_re, sep_im]
  by_cases him : Real.sinh (κ * z.re) * Real.sin (κ * z.im) = 0
  · left
    have hρ2 : 0 < 2 * ρ ^ 2 := by positivity
    refine mul_pos hρ2 (sub_pos.mpr ?_)
    rcases mul_eq_zero.mp him with h | h
    · -- the two events have the same real parameter
      rw [Real.sinh_eq_zero.mp h, Real.cosh_zero, one_mul]
      refine lt_of_le_of_ne (Real.cos_le_one _) fun hc => ?_
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hc
      have hn1 : (n : ℝ) < 0 := by nlinarith
      have hn2 : (-1 : ℝ) < n := by nlinarith
      have h3 : n < 0 := by exact_mod_cast hn1
      have h4 : -1 < n := by exact_mod_cast hn2
      omega
    · -- half way across the strip
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
      have hn1 : (n : ℝ) < 0 := by nlinarith
      have hn2 : (-2 : ℝ) < n := by nlinarith
      have h3 : n < 0 := by exact_mod_cast hn1
      have h4 : -2 < n := by exact_mod_cast hn2
      obtain rfl : n = -1 := by omega
      have hc : Real.cos (κ * z.im) = -1 := by
        rw [← hn]; push_cast; rw [neg_one_mul, Real.cos_neg, Real.cos_pi]
      rw [hc]
      have := Real.cosh_pos (κ * z.re)
      linarith
  · right
    have hρ2 : (2 * ρ ^ 2 : ℝ) ≠ 0 := by positivity
    exact neg_ne_zero.mpr (mul_ne_zero hρ2 him)

theorem analytic_sep (ρ κ : ℝ) (z : ℂ) : AnalyticAt ℂ (sep ρ κ) z := by
  have h : Differentiable ℂ (sep ρ κ) := by
    unfold sep
    fun_prop
  exact h.analyticAt z

/-- **The vacuum is thermal along a boost.** Correlations that are a function `W` of the interval alone, analytic away from
time-like separations, satisfy the KMS condition along the boost of strength `κ` at every distance, with strip `2π/κ`: the
temperature is `ħκ/2π`. -/
theorem thermal_of_interval (hρ : 0 < ρ) (hκ : 0 < κ) {W : ℂ → ℂ} (hW : ∀ w ∈ slitPlane, AnalyticAt ℂ W w) :
    IsThermal (fun z => W (sep ρ κ z)) (2 * Real.pi / κ) where
  pos := div_pos (mul_pos two_pos Real.pi_pos) hκ
  continues z h1 h2 := (hW _ (sep_mem_slitPlane hρ hκ h1 h2)).comp (analytic_sep ρ κ z)
  exchange z _ _ := congrArg W (sep_period hκ.ne' z)

/-- The interval vanishes at the end of the strip `2π/κ`. -/
theorem sep_end (hκ : κ ≠ 0) : sep ρ κ (-(((2 * Real.pi / κ : ℝ) : ℂ) * I)) = 0 := by
  have h := sep_period (ρ := ρ) hκ 0
  rw [sub_zero] at h
  rw [h, sep]
  simp

/-- **There is one temperature.** Correlations `1/σ`, with `σ` the interval, are singular on the light cone. They are thermal
along the boost with strip `2π/κ` and no other. -/
theorem temperature_unique (hρ : 0 < ρ) (hκ : 0 < κ) (b : ℝ) :
    IsThermal (fun z => (sep ρ κ z)⁻¹) b ↔ b = 2 * Real.pi / κ := by
  have hπ := Real.pi_pos
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
  constructor
  · intro h
    have hb := h.pos
    -- the shift is a multiple of the period
    have hsin : Real.sin (κ * (b / 2)) = 0 := by
      have he := h.exchange (1 - (b / 2 : ℝ) * I) (by simp; linarith) (by simp; linarith)
      have hi := congrArg Complex.im (inv_injective he)
      rw [sep_im, sep_im] at hi
      have e1 : (-((b : ℂ) * I) - (1 - ((b / 2 : ℝ) : ℂ) * I)).re = -1 := by simp
      have e2 : (-((b : ℂ) * I) - (1 - ((b / 2 : ℝ) : ℂ) * I)).im = -(b / 2) := by simp; ring
      have e3 : ((1 : ℂ) - ((b / 2 : ℝ) : ℂ) * I).re = 1 := by simp
      have e4 : ((1 : ℂ) - ((b / 2 : ℝ) : ℂ) * I).im = -(b / 2) := by simp
      rw [e1, e2, e3, e4, mul_neg, mul_neg, mul_one, Real.sinh_neg, Real.sin_neg] at hi
      have hs : 0 < Real.sinh κ := Real.sinh_pos_iff.mpr hκ
      have hρ2 : 0 < ρ ^ 2 := by positivity
      have h0 : (4 * ρ ^ 2 * Real.sinh κ) * Real.sin (κ * (b / 2)) = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have hbn : b = n * (2 * Real.pi / κ) := by
      field_simp
      linarith
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := by
        by_contra hle
        push Not at hle
        have : (n : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hπ.le
        nlinarith [mul_pos hκ hb]
      exact_mod_cast this
    -- a wider strip would contain a light-like pair
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · rw [hbn]; norm_num
    exfalso
    have hP : 0 < 2 * Real.pi / κ := by positivity
    have hlt : 2 * Real.pi / κ < b := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      rw [hbn]
      nlinarith
    set z₀ : ℂ := -(((2 * Real.pi / κ : ℝ) : ℂ) * I) with hz₀
    have him : z₀.im = -(2 * Real.pi / κ) := by simp [hz₀]
    have hcont : ContinuousAt (fun z => (sep ρ κ z)⁻¹) z₀ :=
      (h.continues z₀ (by rw [him]; linarith) (by rw [him]; linarith)).continuousAt
    have hval : sep ρ κ z₀ = 0 := sep_end hκ.ne'
    have hpath : Tendsto (fun x : ℝ => z₀ + x) (𝓝[≠] 0) (𝓝 z₀) := by
      have : Continuous fun x : ℝ => z₀ + (x : ℂ) := by fun_prop
      have h0 := this.tendsto 0
      rw [ofReal_zero, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun x : ℝ => (sep ρ κ (z₀ + x))⁻¹ * sep ρ κ (z₀ + x)) (𝓝[≠] 0) (𝓝 0) := by
      have h1 := hcont.tendsto.comp hpath
      have h2 := (analytic_sep ρ κ z₀).continuousAt.tendsto.comp hpath
      have h3 := h1.mul h2
      simp only [hval, mul_zero] at h3
      exact h3
    have hone : ∀ᶠ x : ℝ in 𝓝[≠] 0, (sep ρ κ (z₀ + x))⁻¹ * sep ρ κ (z₀ + x) = 1 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx : x ≠ 0 := hx
      refine inv_mul_cancel₀ fun h0 => ?_
      have hr := congrArg Complex.re h0
      rw [sep_re] at hr
      have e1 : (z₀ + (x : ℂ)).re = x := by simp [hz₀]
      have e2 : (z₀ + (x : ℂ)).im = -(2 * Real.pi / κ) := by simp [hz₀]
      rw [e1, e2, mul_neg, mul_div_cancel₀ _ hκ.ne', Real.cos_neg, Real.cos_two_pi, mul_one, zero_re] at hr
      have hc : 1 < Real.cosh (κ * x) := Real.one_lt_cosh.mpr (mul_ne_zero hκ.ne' hx)
      have hρ2 : 0 < 2 * ρ ^ 2 := by positivity
      nlinarith [mul_pos hρ2 (sub_pos.mpr hc)]
    have := tendsto_nhds_unique (hprod.congr' hone) tendsto_const_nhds
    exact zero_ne_one this
  · rintro rfl
    exact thermal_of_interval hρ hκ (W := fun w => w⁻¹) fun w hw => analyticAt_inv (slitPlane_ne_zero hw)

open DimensionalUnification.Geometry DimensionalUnification.S3 in
/-- **The horizon's bath is the only one at which the vacuum is thermal.** `b` is any bath. The vacuum's correlations along the
boost at `p` are thermal at the temperature of `b` exactly when it is that of the bath in `Spacetime.einstein_iff_reversible`. -/
theorem bath_unique {d : ℕ} (S : Spacetime d) (K : Scales d) (p : Vec d) (hρ : 0 < ρ) (b : ThermalBath) :
    IsThermal (fun z => (sep ρ (K.κ p) z)⁻¹) (K.ħ / b.kT) ↔ b.kT = (S.bath K p).kT := by
  rw [temperature_unique hρ (K.κ_pos p)]
  change K.ħ / b.kT = 2 * Real.pi / K.κ p ↔ b.kT = K.ħ * K.κ p / (2 * Real.pi)
  have h1 := b.hkT.ne'
  have h2 := (K.κ_pos p).ne'
  have h3 := Real.pi_pos.ne'
  rw [div_eq_div_iff h1 h2, eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

end

end DimensionalUnification.Unruh

#print axioms DimensionalUnification.Unruh.thermal_of_interval
#print axioms DimensionalUnification.Unruh.temperature_unique
#print axioms DimensionalUnification.Unruh.bath_unique
