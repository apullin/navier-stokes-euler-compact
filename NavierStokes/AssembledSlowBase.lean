import NavierStokes.GlobalSlowProfiles
import PDE.JetAlgebra.HolomorphicExtension
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The assembled slow base

Reference paths from the natural profile, stress activation and activation stocks, activation
cones, transition ramps and continuations, shape transitions, the nominal profile with its
five-moment certificate, matching cones, holomorphic initial tubes, reserved pulse patches, and
the assembled slow-base scheme.
-/

open scoped BigOperators ContDiff Topology
noncomputable section
namespace NavierStokes
open SmoothParameterIntegral
open Filter Function Set Metric NaturalAxisBridge NaturalAxisData NaturalEntrance NaturalProfile ProfileHistories Real intervalIntegral
theorem dmn (h : p ∈ domain Λ) : domain Λ ∈ 𝓝 p := (domain_isOpen Λ).mem_nhds h
-- === NavierStokes.ReferencePath ===
def StressActivation.logDomain {J : Set ℝ} (hJ : IsOpen J) : RadialDomain := ⟨
  univ ×ˢ J,
  isOpen_univ.prod hJ,
  by simp_all⟩
namespace ReferencePath
open RadialDomain StressActivation
variable {p : Point}
def slopeCutoff δ t := 1 - smoothTransition ((t - δ) / δ)
theorem slopeCutoff_smooth δ : Sm $ slopeCutoff δ := by
  unfold slopeCutoff Sm
  fun_prop
theorem slopeCutoff_mem : slopeCutoff δ t ∈ Icc 0 1 := by
  simp [slopeCutoff, smoothTransition.le_one, smoothTransition.nonneg]
theorem slopeCutoff_one (hd2 : 0 < δ) (ht : t ≤ δ) : slopeCutoff δ t = 1 := by
  grind [slopeCutoff, smoothTransition.zero_of_nonpos, div_nonpos_iff]
theorem slopeCutoff_zero (hd2 : 0 < δ) (ht : 2 * δ ≤ t) : slopeCutoff δ t = 0 := by
  grind [slopeCutoff, smoothTransition.one_of_one_le, le_div_iff₀ hd2]
section
variable (δ G)
def dampedSlope p :=
  slopeCutoff δ p.1 * radialPartial G p
def continuation p :=
  G (0, p.2) + primitive (dampedSlope δ G) p
end
open NaturalAxisCoefficients in
def parameterInterval :=
  Ioo window.left window.right
theorem parameterInterval_open : IsOpen parameterInterval := isOpen_Ioo
abbrev lD := carrier $ logDomain parameterInterval_open
theorem lmem (h : η ∈ parameterInterval) : (y, η) ∈ lD := ⟨trivial, h⟩
def rampLimit := log $ 41 / 40
theorem rampLimit_pos : 0 < rampLimit := log_pos $ by norm_num
def earlyStrip : RadialDomain := ⟨
  Iio rampLimit ×ˢ parameterInterval,
  isOpen_Iio.prod parameterInterval_open,
  fun p ⟨h1, h2⟩ t ht ↦ ⟨(convex_Iio rampLimit).smul_mem_of_zero_mem rampLimit_pos h1 ht, h2⟩⟩
abbrev eS := carrier earlyStrip
theorem emem (h : t < rampLimit) (h' : η ∈ parameterInterval) : (t, η) ∈ eS := ⟨h, h'⟩
section
variable (hd2 : 0 < δ) (hdT : 2 * δ < rampLimit) {G : Field} (hG : SmOn G eS)
include hd2 hdT hG
theorem dampedSlope_smooth :
    SmOn (dampedSlope δ G) lD :=
  (((slopeCutoff_smooth δ).fst'.contDiffOn.mul $ radialPartial_smooth  hG).union_of_isOpen (contDiffOn_const.congr fun q hq ↦ by
    simp_all [slopeCutoff_zero, le_of_lt]
    rfl) earlyStrip.isOpen $ isOpen_lt continuous_const continuous_fst).mono fun p hp ↦ (lt_or_ge _ rampLimit).imp (⟨·, hp.2⟩) $ lt_of_lt_of_le hdT
theorem continuation_smooth :
    SmOn (continuation δ G) lD :=
  (hG.comp (by fun_prop) fun _ hp ↦ emem rampLimit_pos hp.2).add $ primitive_smooth $ dampedSlope_smooth hd2 hdT hG
variable (h : η ∈ parameterInterval)
include h
theorem continuation_hasDerivAt t : HasDerivAt (fun t ↦ continuation δ G (t, η))
      (slopeCutoff δ t * radialPartial G (t, η)) t :=
  (primitive_hasDerivAt (dampedSlope_smooth hd2 hdT hG) $ lmem h).const_add $ G (0, η)
theorem continuation_eq_natural (ht : x ≤ δ) : continuation δ G (x, η) = G (x, η) := by
  unfold continuation primitive
  simp [integral_eq_sub_of_hasDerivAt (by
      intro t ht'
      have htd := le_trans ht'.2 $ sup_le hd2.le ht
      simpa [dampedSlope, slopeCutoff_one hd2 htd] using
        radialPartial_hasDerivAt hG $ emem (by linarith) h)
    $ radial_slice_intervalIntegrable 
      (dampedSlope_smooth hd2 hdT hG) $ lmem h]
end
structure Input where
  scale : ℝ
  scale_pos : 0 < scale
  f : Field
  U : Field
  f_smooth : SmOn f $ domain scale
  U_smooth : SmOn U $ domain scale
  positive : ∀ p ∈ domain scale, 0 ≤ scale * p.1 →
    scale * p.1 ≤ 41 / 10 → 0 < f p
def Input.ofNatural {h j σ Λ C P0}
    {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0}
    (hL2 : 0 < Λ) (F : ProfileFamily d Λ C) : Input := ⟨
  Λ,
  hL2,
  F.f,
  F.U,
  F.natural.f_smooth,
  F.natural.U_smooth,
  F.positive⟩
namespace Input
variable (N : Input)
def endpoint := 4 / scale N
instance : Coe Input ℝ := ⟨endpoint⟩
theorem endpoint_pos : 0 < endpoint N := div_pos four_pos N.scale_pos
theorem rpos y : 0 < N * exp y := mul_pos N.endpoint_pos $ exp_pos y
theorem scale_endpoint : scale N * N = 4 :=
  mul_div_cancel₀ _ N.scale_pos.ne'
def fromLog (p : Point) : Point := (N * exp p.1, p.2)
def logTime X := log $ X / N
def logF : Field := fun p ↦ log $ f N $ fromLog N p
def logU : Field := fun p ↦ U N $ fromLog N p
section
variable (hp : p ∈ eS)
include hp
theorem fromLog_mem :
    fromLog N p ∈ domain N.scale := by
  refine ⟨⟨?_, ?_⟩, hp.2⟩
  all_goals
    simp [rescalePoint, fromLog, ← mul_assoc, scale_endpoint]
    nlinarith [exp_pos p.1, (lt_log_iff_exp_lt $ by norm_num).1 hp.1]
theorem fromLog_f_pos :
    0 < f N (fromLog N p) := by
  apply positive N _ $ fromLog_mem N hp
  all_goals
    simp [fromLog, ← mul_assoc, scale_endpoint]
    nlinarith [exp_pos p.1, (lt_log_iff_exp_lt $ by norm_num).1 hp.1]
omit hp
theorem logF_smooth : SmOn N.logF
    eS :=
  (N.f_smooth.comp (by
    unfold fromLog
    fun_prop) fun _ ↦ fromLog_mem N).log fun _ ↦ ne_of_gt ∘ fromLog_f_pos N
theorem logU_smooth : SmOn N.logU
    eS :=
  N.U_smooth.comp (by
    unfold fromLog
    fun_prop) fun _ ↦ fromLog_mem N
include hp
theorem radialPartial_log :
    let q := fromLog N p
    radialPartial N.logF p = q.1 * radialPartial N.f q / f N q ∧
      radialPartial N.logU p = q.1 * radialPartial N.U q := by
  have d {F} (hF : SmOn F _) := (radial_deriv $ hF.contDiffAt $ dmn $ fromLog_mem N hp).scomp p.1 $ (hasDerivAt_exp _).const_mul _
  simp [fromLog, (radialPartial_hasDerivAt N.logF_smooth hp).unique $ (d N.f_smooth).log $ ne_of_gt $ fromLog_f_pos N hp, (radialPartial_hasDerivAt N.logU_smooth hp).unique $ d N.U_smooth]
end
section
variable {X t η : ℝ} (hX : 0 < X)
include hX
theorem fromLog_logTime :
    fromLog N (logTime N X, η) = (X, η) := by
  unfold fromLog logTime
  grind [exp_log $ div_pos hX _, endpoint_pos]
theorem logTime_le_iff :
    logTime N X ≤ t ↔ X ≤ N * exp t := by
  simp [logTime, log_le_iff_le_exp, div_le_iff₀', hX, endpoint_pos]
theorem le_logTime_iff :
    t ≤ logTime N X ↔ N * exp t ≤ X := by
  simp [logTime, le_log_iff_exp_le, le_div_iff₀', hX, endpoint_pos]
theorem logTime_hasDerivAt : HasDerivAt N.logTime (1 / X) X := by
  apply (((hasDerivAt_id X).div_const _).log ?_).congr_deriv
  all_goals grind [endpoint_pos]
end
def radialDomain : RadialDomain := ⟨
  {p | -20 < scale N * p.1 ∧ p.2 ∈ parameterInterval},
  (isOpen_lt continuous_const $ continuous_const.mul continuous_fst).inter
    $ parameterInterval_open.preimage continuous_snd,
  fun p hp t ⟨_, _⟩ ↦ ⟨by
    rw [mul_left_comm]
    by_cases hs : scale N * p.1 ≤ 0
    all_goals nlinarith [hp.1], hp.2⟩⟩
theorem endpoint_f_pos (hetaq2 : η ∈ parameterInterval) : 0 < f N (N, η) := by
  simpa [fromLog] using fromLog_f_pos N $ emem rampLimit_pos hetaq2
variable (δ)
def refF : Field := fun p ↦ if p.1 ≤ N then f N p else
  exp $ continuation δ N.logF (logTime N p.1, p.2)
def refU : Field := fun p ↦ if p.1 ≤ N then U N p else
  continuation δ N.logU (logTime N p.1, p.2)
section
variable (hp : p ∈ carrier N.radialDomain)
include hp
theorem natural_mem_of_le_endpoint (hX : p.1 ≤ N) : p ∈ domain N.scale :=
  ⟨⟨hp.1, by
    unfold rescalePoint
    nlinarith [scale_endpoint N, scale_pos N]⟩, hp.2⟩
theorem refF_pos (hX : 0 ≤ p.1) :
    0 < refF N δ p := by
  unfold refF
  split_ifs with hx
  swap
  positivity
  apply positive N _ $ natural_mem_of_le_endpoint N hp hx
  all_goals nlinarith [scale_endpoint N, scale_pos N]
end
theorem gluedLogtime_smooth {G Glog Gbef Gaft : Field}
    (hlog : SmOn Glog lD)
    (hbef : SmOn Gbef $ carrier N.radialDomain ∩ {p | p.1 < N})
    (hpos : ∀ {q}, q.2 ∈ parameterInterval → 0 < q.1 → G q = Glog (logTime N q.1, q.2))
    (hG : G = fun p ↦ if p.1 ≤ endpoint N then Gbef p else Gaft p) :
    SmOn G N.radialDomain.carrier :=
  (((hlog.comp (by
    unfold logTime
    fun_prop (disch := grind [endpoint_pos])) fun q hq ↦ lmem hq.2).congr fun q hq ↦ hpos hq.2 hq.1).union_of_isOpen (hbef.congr fun q ↦ by grind) (isOpen_Ioi.prod parameterInterval_open) $ (isOpen _).inter $ isOpen_lt continuous_fst continuous_const).mono fun p ↦ by grind [endpoint_pos, radialDomain]
variable {δ} (hd2 : 0 < δ) (hdT : 2 * δ < rampLimit) (hetaq2 : p.2 ∈ parameterInterval)
include hd2 hdT hetaq2
theorem ref_aux (hX : 0 < p.1) (ht : logTime N p.1 ≤ δ) :
    let q := (logTime N p.1, p.2)
    f N p = exp (continuation δ N.logF q) ∧ U N p = continuation δ N.logU q := by
  have := fromLog_f_pos N $ emem (by linarith) hetaq2
  simp_all [continuation_eq_natural, logF_smooth, logU_smooth, logF, logU, exp_log, fromLog_logTime]
theorem ref_eq_natural (hX : p.1 ≤ N * exp δ) :
    refF N δ p = f N p ∧ refU N δ p = U N p := by
  unfold refF refU
  grind [ref_aux, endpoint_pos, logTime_le_iff]
omit hetaq2
theorem ref_logtime (h : η ∈ parameterInterval) (hX : 0 < X) :
    refF N δ (X, η) = exp (continuation δ N.logF (logTime N X, η)) ∧
      refU N δ (X, η) = continuation δ N.logU (logTime N X, η) := by
  unfold refF refU
  split_ifs
  exact ref_aux N hd2 hdT h hX $ le_trans ((logTime_le_iff N hX).2 $ by simp_all) hd2.le
  grind
theorem refF_smooth :
    SmOn (refF N δ) N.radialDomain.carrier :=
  gluedLogtime_smooth N
    (continuation_smooth hd2 hdT N.logF_smooth).exp
    (N.f_smooth.mono fun _ ↦ by grind [natural_mem_of_le_endpoint])
    (ref_logtime N hd2 hdT · · |>.1)
    rfl
theorem refU_smooth :
    SmOn (refU N δ) N.radialDomain.carrier :=
  gluedLogtime_smooth N
    (continuation_smooth hd2 hdT N.logU_smooth)
    (N.U_smooth.mono fun _ ↦ by grind [natural_mem_of_le_endpoint])
    (ref_logtime N hd2 hdT · · |>.2)
    rfl
def histories
    (P0 : Rfn) (hP0 : Sm P0) : Profiles N.radialDomain := ⟨
  refF N δ,
  refU N δ,
  refF_smooth N hd2 hdT,
  refU_smooth N hd2 hdT,
  P0,
  fun _ _ ↦ hP0.contDiffAt⟩
include hetaq2
theorem _root_.NavierStokes.ReferenceJetBounds.spec_slope (hX : 0 < p.1) :
    p.1 * radialPartial (refF N δ) p / refF N δ p = slopeCutoff δ (logTime N p.1) * (p.1 * radialPartial N.f p / f N p) ∧
      p.1 * radialPartial (refU N δ) p = slopeCutoff δ (logTime N p.1) * (p.1 * radialPartial N.U p) := by
  have hm : p ∈ carrier N.radialDomain := ⟨by nlinarith [scale_pos N], hetaq2⟩
  have hd {G} (hG : SmOn G eS) := (continuation_hasDerivAt hd2 hdT hG hetaq2 _).comp _ $ logTime_hasDerivAt N hX
  rw [mul_div_assoc, ((radialPartial_hasDerivAt  (refF_smooth N hd2 hdT) hm).log $ by grind [refF_pos]).unique $ (hd N.logF_smooth).congr_of_eventuallyEq $ eventually_of_mem (Ioi_mem_nhds hX) fun X hX ↦ by simp_all [ref_logtime], (radialPartial_hasDerivAt  (refU_smooth N hd2 hdT) hm).unique $ (hd N.logU_smooth).congr_of_eventuallyEq $ eventually_of_mem (Ioi_mem_nhds hX) fun X hX ↦ by simp_all [ref_logtime]]
  grind [radialPartial_log, emem, fromLog_logTime, slopeCutoff_zero]
end Input
end ReferencePath
-- === NavierStokes.ReferenceJetBounds ===
namespace ReferenceJetBounds
open AxisEvaluation AxisReference ReferencePath Input NaturalAxisCoefficients AnalyticInputs CoefficientProfile RadialDomain
variable {p : Point} {P0}
section
variable {F : ProfileHistories.Field} (hF : SmAt F p)
include hF
theorem parameterPartial_eq_partialEta :
    parameterPartial F p = partialEta F p := (parameter_deriv hF).deriv.symm
theorem radialPartial_eq_partialY :
    radialPartial F p = partialY F p := (radial_deriv hF).deriv.symm
end
variable {h j σ} (v : CoefficientFamily h j σ P0) (k m)
def jetConstant :=
  jetBound v.epsilon 5 k m * (‖referencePair v‖ + 1)
theorem jetConstant_nonneg : 0 ≤ jetConstant v k m := mul_nonneg (jetBound_nonneg v.epsilon_pos k m)
    $ by positivity
variable {v}
theorem coefficient_jet_bound {x} (hx : ‖x - referencePair v‖ ≤ 1) k m (hp : abs p.1 ≤ 5) :
    |mixedSeries x.1 k m p| ≤ jetConstant v k m ∧
      |mixedSeries x.2 k m p| ≤ jetConstant v k m := by
  constructor
  all_goals exact le_trans (mixedSeries_bound v.epsilon_pos _ k m hp) $ mul_le_mul_of_nonneg_left (by linarith [norm_le_norm_add_norm_sub' x $ referencePair v, norm_fst_le x, norm_snd_le x]) $ jetBound_nonneg v.epsilon_pos k m
variable {Λ C} {d : AnalyticInputs h j σ P0} (F : CoefficientProfile d Λ C) (hLam : 0 < Λ)
include hLam
theorem natural_U_bounds (hp : rescalePoint Λ p ∈ entranceSet) :
    |Λ * (F.family.U p - U j p.2)| ≤ jetConstant d.coefficients 0 0 ∧
      |Λ * (parameterPartial F.family.U p - 4)| ≤ jetConstant d.coefficients 0 1 ∧
        |Λ * p.1 * radialPartial F.family.U p| ≤ 5 * jetConstant d.coefficients 1 0 := by
  have hdom := entrance_mem_strip hp
  have := d.epsilon_pos
  rw [parameterPartial_eq_partialEta ?_, radialPartial_eq_partialY ?_, U_eq, axialField_partialY hLam.ne', axialField, affineProfile_partialEta
      (profile_smooth  this _) _ Λ hdom $ uStar_hasDerivAt j _, affineProfile, add_sub_cancel_left, add_sub_cancel_left, partialEta_profile  this _ hdom, partialY_profile  this _ hdom]
  field_simp
  rw [abs_mul]
  have c k m := (coefficient_jet_bound F.norm_ball k m $ entrance_abs_le_five hp).2
  use mixedSeries_zero _ ▸ c 0 0, c 0 1, by
    gcongr
    exacts [entrance_abs_le_five hp, c 1 0]
  all_goals exact F.family.natural.U_smooth.contDiffAt $ dmn hdom
omit hLam
theorem natural_log_bound (hsig : 0 < σ) (hC : 0 < C) (hscale : stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ) (hp : rescalePoint Λ p ∈ entranceSet) :
    |parameterPartial F.family.f p / F.family.f p - Λ * realGradient h j σ p.2| ≤
      8 * jetConstant d.coefficients 0 1 := by
  have hphi := coefficient_phi_lower hsig (profileErrorConstant_nonneg d)
    hscale _ F.norm_error hp.1.1 hp.1.2 $ original_interval_interior hp.2
  have hphipos := lt_trans (one_div_pos.2 $ by norm_num) hphi
  have hd := entrance_mem_strip hp
  rw [parameterPartial_eq_partialEta ?_, f_eq, angularField, angularProfile_parameter_log_derivative
    (profile_smooth  d.epsilon_pos _) hd
    (by
      unfold realAmplitude
      positivity) hphipos
    $ realAmplitude_hasDerivAt d Λ C $ Ioo_subset_Icc_self hd.2, add_sub_cancel_left, abs_div, abs_of_pos hphipos, div_le_iff₀ hphipos, partialEta_profile  d.epsilon_pos _ hd]
  nlinarith [coefficient_jet_bound F.norm_ball 0 1 $ entrance_abs_le_five hp, jetConstant_nonneg d.coefficients 0 1]
  exact F.family.natural.f_smooth.contDiffAt $ dmn hd
def amplitudeConstant (d : AnalyticInputs h j σ P0) Λ G :=
  normalizationThreshold d Λ * jetConstant d.coefficients 0 0 *
    (1 + Λ * G + 8 * jetConstant d.coefficients 0 1)
theorem natural_amplitude_bounds (hsigq : 0 < σ) (hL2 : 0 < Λ) (hC : 0 < C) (hscale : stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ) (hG : 0 ≤ G) (hp : rescalePoint Λ p ∈ entranceSet) (hgrad : |realGradient h j σ p.2| ≤ G) :
    |F.family.f p| ≤ amplitudeConstant d Λ G / C ∧
      |parameterPartial F.family.f p| ≤ amplitudeConstant d Λ G / C := by
  have := abs_le.1 $ natural_log_bound F hsigq hC hscale hp
  have : 0 < F.family.f p := F.family.positive p (entrance_mem_strip hp) hp.1.1 hp.1.2
  simp only [amplitudeConstant, mul_div_right_comm]
  refine (fun hf0 ↦ have := le_trans (abs_nonneg _) hf0
    ⟨le_trans hf0 $ le_mul_of_one_le_right this $ by nlinarith, ?_⟩) ?_
  simp [f_eq, angularField, angularProfile, realAmplitude, abs_div, abs_of_pos hC]
  exact mul_le_mul_of_nonneg (realAmplitude_le_threshold d hL2 hC $ Ioo_subset_Icc_self $ original_interval_interior hp.2)
    (mixedSeries_zero _ ▸ (coefficient_jet_bound F.norm_ball 0 0 $ entrance_abs_le_five hp).1) (by positivity) $ jetConstant_nonneg _ 0 0
  rw [← mul_div_cancel₀ (parameterPartial _ p), abs_mul]
  gcongr
  rw [abs_le] at *
  constructor
  all_goals nlinarith
def holdSet : Set Point := Icc 0 110 ×ˢ uIcc1
variable (N : Input) (hX : 0 ≤ p.1)
include hX
theorem reference_mem (heta : p.2 ∈ uIcc1) : p ∈ carrier N.radialDomain := ⟨by nlinarith [scale_pos N], original_interval_interior heta⟩
include hLam
theorem initial_entrance (hupper : p.1 ≤ 4 / Λ) (heta : p.2 ∈ uIcc1) :
    rescalePoint Λ p ∈ entranceSet := by
  rw [le_div_iff₀' hLam] at hupper
  refine ⟨⟨?_, ?_⟩, heta⟩
  all_goals
    unfold rescalePoint
    nlinarith
omit hLam hX
theorem endpoint_mem (heta : η ∈ uIcc1) :
    (endpoint N, η) ∈ domain N.scale :=
  ⟨by norm_num [rescalePoint, scale_endpoint], original_interval_interior heta⟩
theorem exists_transition_control (heq3 : 0 < ε) :
    ∃ δ > 0, 2 * δ < rampLimit ∧ ∀ p, endpoint N ≤ p.1 → p.2 ∈ uIcc1 → let q := (endpoint N, p.2)
      let F := refF N δ
      |F p - f N q| < ε ∧ |refU N δ p - U N q| < ε ∧
      |parameterPartial (refU N δ) p - parameterPartial N.U q| < ε ∧
      |parameterPartial F p / F p - parameterPartial N.f q / f N q| < 1 ∧
      |parameterPartial F p - parameterPartial N.f q| < ε := by
  have key {G ψ} (hG : SmOn G eS) (hP : Sm ψ) : ∀ᶠ δ in 𝓝[>] 0, ∀ {t η A A'}, 0 ≤ t → η ∈ uIcc1 → EqOn A (fun y ↦ ψ (continuation δ G (t, y)) - ψ (G (0, y))) parameterInterval → HasDerivAt A A' η →
      |A η| < min ε 1 ∧ abs A' < min ε 1 := by
    have hO : IsOpen {p : R2 × ℝ | (p.1.1 * p.1.2, p.2) ∈ eS} := earlyStrip.isOpen.preimage $ by fun_prop
    let g (a : R2) y v := slopeCutoff 1 (a.2 * v) * radialPartial G (v * (a.1 * a.2), y)
    let M a y := ψ (G (0, y) + a.1 * a.2 * ∫ v in 0..1, g a y v) - ψ (G (0, y))
    filter_upwards [nhdsWithin_le_nhds $ isCompact_Icc.eventually_forall_of_forall_eventually (P := fun δ u ↦ ∀ η ∈ uIcc1, ∀ k : Fin 2, |iteratedDeriv k (M (δ, u)) η| < min ε 1) fun u _ ↦ isCompact_Icc.eventually_forall_of_forall_eventually fun η hy ↦ eventually_all.2 fun k ↦ ((contDiffAt_partial_iteratedFDeriv M k _ _ $ by
      have := hG.contDiffAt_open earlyStrip.isOpen $ emem rampLimit_pos $ original_interval_interior hy
      have := (contDiffOn_intervalIntegral_of_smoothAt hO zero_le_one (F := uncurry g) fun p hp v hv ↦ by
        have := (radialPartial_smooth hG).contDiffAt_open earlyStrip.isOpen $ scale_mem earlyStrip _ hp v hv
        unfold SmAt g slopeCutoff
        fun_prop).contDiffAt_open hO (x := ((0, u), η)) ⟨by simp [rampLimit_pos], original_interval_interior hy⟩
      unfold SmAt
      fun_prop).continuousAt.eval_const fun _ ↦ 1).abs.eventually_lt continuousAt_const $ by simp [M, heq3], Ioo_mem_nhdsGT $ half_pos rampLimit_pos] with δ hc ⟨hd2, hd1⟩ t η A A' ht hetaq2 hA hA'
    have : A =ᶠ[𝓝 η] M (δ, min 2 (t / δ)) := by
      filter_upwards [parameterInterval_open.mem_nhds $ original_interval_interior hetaq2] with y hy
      simp only [hA hy, min_def, le_div_iff₀ hd2]
      split_ifs with h
      rw [show continuation δ G (t, y) = continuation δ G (2 * δ, y) by grind [integral_zero, integral_eq_sub_of_hasDerivAt (fun s (hs : s ∈ uIcc (2 * δ) t) ↦ by simpa [slopeCutoff_zero hd2 $ (uIcc_of_le h ▸ hs).1] using continuation_hasDerivAt hd2 (by linarith) hG hy s) intervalIntegrable_const]]
      all_goals
        unfold continuation dampedSlope
        grind [primitive_eq_mul_average, average, slopeCutoff]
    simpa [this.eq_of_nhds, ← hA'.deriv, this.deriv_eq] using hc _ ⟨by positivity, min_le_left _ _⟩ η hetaq2
  apply Eventually.exists (f := 𝓝[>] 0)
  filter_upwards [key N.logU_smooth contDiff_fun_id, key N.logF_smooth contDiff_fun_id, key N.logF_smooth contDiff_exp, Ioo_mem_nhdsGT $ half_pos rampLimit_pos] with δ hU hL hE ⟨hd2, hdr⟩
  use hd2, by linarith
  intro p hX hetaq2
  have h0 := lt_of_lt_of_le N.endpoint_pos hX
  have hm := reference_mem N h0.le hetaq2
  have hF := parameterPartial_hasDerivAt (refF_smooth N hd2 $ by linarith) hm
  have hq := dmn $ endpoint_mem N hetaq2
  have hf := parameter_deriv $ N.f_smooth.contDiffAt hq
  have ht := log_nonneg $ (one_le_div $ endpoint_pos N).2 hX
  have := hU ht hetaq2 ?_ $ (parameterPartial_hasDerivAt (refU_smooth N hd2 $ by linarith) hm).sub (parameter_deriv $ N.U_smooth.contDiffAt hq :)
  have := hL ht hetaq2 ?_ $ (hF.log $ by grind [refF_pos]).sub $ hf.log $ ne_of_gt $ endpoint_f_pos N hm.2
  have := hE ht hetaq2 ?_ $ hF.sub hf
  simp_all
  all_goals
    intro y hy
    simp [ref_logtime N hd2 (by linarith) hy h0, logF, logU, fromLog, exp_log $ endpoint_f_pos N hy, logTime]
theorem logtime_entrance (hX : 0 < p.1) (heta : p.2 ∈ uIcc1) (ht : logTime N p.1 < rampLimit) :
    rescalePoint N.scale p ∈ entranceSet := by
  simp [logTime, rampLimit, log_lt_log_iff, hX, endpoint_pos, div_lt_iff₀] at ht
  refine ⟨⟨?_, ?_⟩, heta⟩
  all_goals
    unfold rescalePoint
    nlinarith [scale_endpoint N, scale_pos N]
abbrev referenceInput := ofNatural hLam F.family
variable {F G : ProfileHistories.Field} {x y η} (hF : SmAt F (x, η)) (hG : SmAt G (y, η))
include hF hG
theorem first_parameter_difference :
    iteratedDeriv 1 (fun z ↦ F (x, z) - G (y, z)) η =
      parameterPartial F (x, η) - parameterPartial G (y, η) := by
  simpa using ((parameter_deriv hF).fun_sub (parameter_deriv hG :)).deriv
theorem first_log_difference
    (hFn : F (x, η) ≠ 0) (hGn : G (y, η) ≠ 0) :
    iteratedDeriv 1 (fun z ↦ log (F (x, z)) - log (G (y, z))) η =
      parameterPartial F (x, η) / F (x, η) - parameterPartial G (y, η) / G (y, η) := by
  simpa using (((parameter_deriv hF).log hFn).fun_sub $ (parameter_deriv hG).log hGn).deriv
end ReferenceJetBounds
-- === NavierStokes.StressActivation ===
namespace StressActivation
open FlatCutoff ReferencePath RadialDomain
open OutgoingSchedule hiding primitive
open ParametricFlatFactor hiding primitive
attribute [local instance] instPHCarrier
variable {p} {L F : Field} {y}
section
variable (T κ y : ℝ)
def activation :=
  (1 - κ) * sigma (y / T)
def damping := 1 - activation T κ y
theorem damping_pos (hk : κ ∈ Ioc 0 1) : 0 < damping T κ y := by
  unfold damping activation
  nlinarith [sigma_le_one $ y / T, hk.1, hk.2]
variable {y}
theorem damping_smooth : Sm $ damping T κ := by
  unfold damping activation Sm
  fun_prop
theorem activation_zero {T} (hT : 0 < T) κ (hy : y ≤ 0) :
    activation T κ y = 0 := by
  grind [activation, sigma_zero, div_nonpos_iff]
def controlled F := fun p ↦
  F (0, p.2) + primitive (fun q ↦ damping T κ q.1 * radialPartial F q) p
section
variable {T κ} (hF : SmOn F lD)
include hF
theorem controlled_smooth :
    SmOn (controlled T κ F) lD :=
  (hF.comp (by fun_prop) fun _ hp ↦ lmem hp.2).add $ primitive_smooth $ (damping_smooth T κ).fst'.contDiffOn.mul $ radialPartial_smooth hF
variable (heta : η ∈ parameterInterval)
include heta
theorem controlled_hasDerivAt :
    deriv (fun x ↦ controlled T κ F (x, η)) y =
      damping T κ y * radialPartial F (y, η) :=
  ((primitive_hasDerivAt
      ((damping_smooth T κ).fst'.contDiffOn.mul
        $ radialPartial_smooth hF) $ lmem heta).const_add $ F (0, η)).deriv
theorem controlled_sub :
    controlled T κ F (y, η) =
      F (y, η) - primitive (fun q ↦ activation T κ q.1 * radialPartial F q) (y, η) := by
  have hi := radial_slice_intervalIntegrable (radialPartial_smooth hF) $ lmem (y := y) heta
  unfold controlled primitive damping
  simp [sub_mul, integral_sub hi $ hi.continuousOn_mul (by
    unfold activation
    fun_prop : Continuous (activation T κ)).continuousOn, integral_eq_sub_of_hasDerivAt (f := fun t ↦ F (t, η)) (fun t _ ↦ radialPartial_hasDerivAt hF $ lmem heta) hi]
  ring
end
theorem flatFactor_local (hJ : IsOpen J)
    (hb : SmOn (b : (R2 × ℝ) × ℝ → ℝ) $ J ×ˢ univ) :
    SmOn (factor 1 0 b) $ J ×ˢ univ := by
  intro p hp
  choose r hr hrs using nhds_basis_closedBall.mem_iff.mp $ hJ.mem_nhds hp.1
  let χ : ContDiffBump p.1 := ⟨_, _, half_pos hr, half_lt_self hr⟩
  refine ((factor_contDiff one_pos 0 (b := fun q ↦ χ q.1 * b q) $ contDiff_iff_contDiffAt.2 fun q ↦ ?_).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  by_cases hq : q.1 ∈ J
  exact χ.contDiff.fst'.contDiffAt.mul $ hb.contDiffAt $ prod_mem_nhds (hJ.mem_nhds hq) univ_mem
  exact contDiffAt_const.congr_of_eventuallyEq $ notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hq $ hrs $ χ.tsupport_eq ▸ tsupport_comp_subset_preimage _ continuous_fst $ tsupport_mul_subset_left h
  filter_upwards [continuousAt_fst.eventually χ.eventuallyEq_one] with q hq
  simp [factor, kernel, hq]
variable (y)
def stepDenominator :=
  edge 1 (y / T) + edge 1 (1 - y / T)
theorem stepDenominator_pos : 0 < stepDenominator T y :=
  sigma_denom_pos _
theorem stepDenominator_smooth : Sm $ stepDenominator T := by
  have := edge_contDiff (n := ⊤) one_pos
  unfold stepDenominator Sm
  fun_prop
end
theorem activation_flat_form {T} (hT : 0 < T) κ y :
    activation T κ y = (1 - κ) * edge (T ^ 2) y / stepDenominator T y := by
  unfold activation sigma stepDenominator edge
  field_simp
  simp
def meanExp x :=
  average (exp ·.1) (x, 0)
theorem meanExp_smooth : Sm meanExp := contDiffOn_univ.1 $ contDiffOn_intervalIntegral_of_smoothAt isOpen_univ zero_le_one fun _ _ _ _ ↦ by
  unfold SmAt
  fun_prop
theorem exp_sub_one x : exp x - 1 = x * meanExp x := by
  simp [meanExp, ← primitive_eq_mul_average _ (x, 0), primitive]
def referenceAngular (L : Field) := fun p ↦ exp $ L p
def activatedAngular T κ L :=
  fun p ↦ exp $ controlled T κ L p
def referenceP1 L p := -2 * radialPartial L p
def radius X0 y := X0 * exp y
inductive HistoryRow
  | mass | angular | transport | energy | pressure
def radialDensity : HistoryRow → ℝ → ℝ → ℝ → ℝ
  | .mass, _, _, u => u
  | .angular, x, f, _ => 2 * x * f
  | .transport, x, f, u => u * (2 * x * f)
  | .energy, x, f, u => u ^ 2 - x * f ^ 2
  | .pressure, _, f, _ => f ^ 2
section
variable (X0)
def logDensity (f U : Field) r p :=
  radius X0 p.1 * radialDensity r (radius X0 p.1) (f p) (U p)
def logHistory (initial : HistoryRow → Rfn)
    f U r p :=
  initial r p.2 + primitive (logDensity X0 f U r) p
theorem logDensity_smooth
    (hf : SmOn f lD)
    (hU : SmOn V lD) r :
    SmOn (logDensity X0 f V r) lD := by
  cases r
  all_goals
    unfold logDensity radius radialDensity SmOn
    fun_prop
end
section
variable {D}
open Profiles
def profileDensity (P : Profiles D)
    r p := radialDensity r p.1 (f P p) $ U P p
variable (P : Profiles D)
def profileHistory : HistoryRow → Field
  | .mass => M P
  | .angular => I P
  | .transport => J P
  | .energy => S P
  | .pressure => pressure P
def profileInitial : HistoryRow → Rfn
  | .pressure => pressure0 P
  | _ => fun _ ↦ 0
variable (r)
theorem profileHistory_eq_initial_add_primitive p :
    profileHistory P r p = profileInitial P r p.2 + primitive (profileDensity P r) p := by
  cases r
  all_goals
    unfold profileInitial
    simp
    rfl
theorem profileDensity_smooth :
    SmOn (profileDensity P r) D := by
  cases r
  exact U_smooth P
  exact H_smooth P
  exact transportDensity_smooth P
  exact energyDensity_smooth P
  exact P.f_smooth.pow 2
theorem profileHistory_smooth :
    SmOn (profileHistory P r) D := by
  cases r
  exact M_smooth P
  exact I_smooth P
  exact J_smooth P
  exact S_smooth P
  exact pressure_smooth P
end
def logPullback (X0 : ℝ) (F : Field) : Field :=
  fun p ↦ F (radius X0 p.1, p.2)
namespace FromReference
open Input
variable (N : Input)
theorem logTime_radius : logTime N (N * exp y) = y := by
  simp [logTime, endpoint_pos, ne_of_gt]
attribute [local simp] logPullback radius ref_logtime rpos logTime_radius
section
variable (δ)
def refLog := continuation δ N.logF
def refAxial := continuation δ N.logU
variable {δ} (hd : 0 < δ) (hdT : 2 * δ < rampLimit)
include hd hdT
theorem refLog_smooth :
    SmOn (refLog N δ) lD :=
  continuation_smooth hd hdT N.logF_smooth
theorem refAxial_smooth :
    SmOn (refAxial N δ) lD :=
  continuation_smooth hd hdT N.logU_smooth
variable (y : ℝ) {η} (heta : η ∈ parameterInterval)
include heta
theorem refF_logPullback :
    logPullback N (refF N δ) (y, η) = referenceAngular (refLog N δ) (y, η) := by
  simp_all
  rfl
theorem refU_logPullback :
    logPullback N (refU N δ) (y, η) = refAxial N δ (y, η) := by
  simp_all
  rfl
end
section
variable (T κ δ)
def f := fun p ↦
  if p.1 ≤ endpoint N then refF N δ p else
    activatedAngular T κ (refLog N δ) (logTime N p.1, p.2)
def U := fun p ↦
  if p.1 ≤ endpoint N then refU N δ p else
    controlled T κ (refAxial N δ) (logTime N p.1, p.2)
theorem f_pos (hp : p ∈ carrier N.radialDomain) (hX : 0 ≤ p.1) :
    0 < f N T κ δ p := by
  unfold f activatedAngular
  split_ifs
  exact refF_pos N δ hp hX
  positivity
end
theorem log_radius_mem y {η} (heta : η ∈ parameterInterval) :
    (radius N y, η) ∈ carrier N.radialDomain :=
  ⟨by
    unfold radius
    nlinarith [scale_pos N, rpos N y], heta⟩
variable {T δ : ℝ} (hT : 0 < T) (hd : 0 < δ) (hdT : 2 * δ < rampLimit) (κ)
include hT hd hdT
theorem eq_logtime (heta : p.2 ∈ parameterInterval) (hX : 0 < p.1) :
    let q := (logTime N p.1, p.2)
    f N T κ δ p = activatedAngular T κ (refLog N δ) q ∧ U N T κ δ p = controlled T κ (refAxial N δ) q := by
  intro q
  unfold f U
  split_ifs
  have c {F} (hF : SmOn F lD) : controlled T κ F q = F q := by
    rw [controlled_sub hF heta, primitive, integral_zero_ae $ .of_forall fun x hx ↦ by simp [activation_zero hT κ (uIoc_of_ge ((logTime_le_iff (t := 0) N hX).2 $ by simp_all) ▸ hx).2]]
    grind
  simp [activatedAngular, refLog_smooth, refAxial_smooth, *]
  exact ref_logtime N hd hdT heta hX
  grind
theorem f_smooth :
    SmOn (f N T κ δ) N.radialDomain :=
  gluedLogtime_smooth N
    (controlled_smooth $ refLog_smooth N hd hdT).exp
    ((refF_smooth N hd hdT).mono inter_subset_left)
    (eq_logtime N hT hd hdT κ · · |>.1)
    rfl
theorem U_smooth :
    SmOn (U N T κ δ) N.radialDomain :=
  gluedLogtime_smooth N
    (controlled_smooth $ refAxial_smooth N hd hdT)
    ((refU_smooth N hd hdT).mono inter_subset_left)
    (eq_logtime N hT hd hdT κ · · |>.2)
    rfl
def histories (P0 : Rfn) (hP0 : Sm P0) :
    Profiles N.radialDomain := ⟨
  f N T κ δ,
  U N T κ δ,
  f_smooth N hT hd hdT κ,
  U_smooth N hT hd hdT κ,
  P0,
  fun _ _ ↦ hP0.contDiffAt⟩
variable (y : ℝ) {η} (heta : η ∈ parameterInterval)
include heta
attribute [local simp] eq_logtime
theorem f_logPullback :
    logPullback N (f N T κ δ) (y, η) =
      activatedAngular T κ (refLog N δ) (y, η) := by
  simp_all
theorem U_logPullback :
    logPullback N (U N T κ δ) (y, η) =
      controlled T κ (refAxial N δ) (y, η) := by
  simp_all
end FromReference
def actualP1 T κ L (p : Point) :=
  -2 * deriv (fun y ↦ log $ activatedAngular T κ L (y, p.2)) p.1
section
variable (X0)
def velocity (f : Field) p :=
  sqrt (2 * radius X0 p.1) * f p
def referenceP2 L U p :=
  -2 * radialPartial U p / velocity X0 (referenceAngular L) p
end
section
variable (T κ X0) (L U : Field) (p : Point)
def actualP2 :=
  -2 * deriv (fun y ↦ controlled T κ U (y, p.2)) p.1 /
    velocity X0 (activatedAngular T κ L) p
def shearSlope :=
  actualP2 T κ X0 L U p / actualP1 T κ L p
def shearSize :=
  actualP1 T κ L p + actualP2 T κ X0 L U p ^ 2 / actualP1 T κ L p
end
theorem actualP1_eq T κ (hL : SmOn L lD) y {η} (heta : η ∈ parameterInterval) :
    actualP1 T κ L (y, η) = damping T κ y * referenceP1 L (y, η) := by
  unfold actualP1 activatedAngular referenceP1
  simp_all [controlled_hasDerivAt]
  ring
theorem actualP2_eq T κ {X0 U} (hU : SmOn U lD) y {η} (heta : η ∈ parameterInterval) :
    actualP2 T κ X0 L U (y, η) = damping T κ y * referenceP2 X0 L U (y, η) *
      (referenceAngular L (y, η) / activatedAngular T κ L (y, η)) := by
  unfold actualP2 referenceP2 velocity referenceAngular
  simp_all [controlled_hasDerivAt]
  field_simp
end StressActivation
-- === NavierStokes.ActivationBounds ===
namespace ActivationBounds
open StressActivation ReferencePath ParametricFlatFactor FlatPrimitive
variable {F : Field} {T}
abbrev ScaledPoint := R2 × Point
def scaledDomain (J : Set ℝ) : Set ScaledPoint := univ ×ˢ univ ×ˢ J
abbrev sD := scaledDomain parameterInterval
def parameterFactor (B : ScaledPoint → ℝ) (q : ScaledPoint) :=
  q.2.1 ^ 2 * stepDenominator 1 q.2.1 *
    factor 1 0 (fun q ↦ B (q.1.1, (q.2, q.1.2)) / stepDenominator 1 q.2) ((q.1, q.2.2), q.2.1)
theorem parameterFactor_smooth (hB : SmOn B sD) :
    SmOn (parameterFactor B) sD := by
  have := stepDenominator_smooth 1
  exact .mul (by fun_prop) $ (flatFactor_local (isOpen_univ.prod parameterInterval_open) $ (hB.comp (by fun_prop) fun _ ↦ by simp_all [scaledDomain]).div (by fun_prop) fun q ↦ by grind [stepDenominator_pos]).comp (by fun_prop) fun _ ↦ by simp_all [scaledDomain]
theorem parameterFactor_identity :
    primitive (fun z ↦ activation 1 κ z.1 * B (q, z)) p =
      p.1 * activation 1 κ p.1 * parameterFactor B (q, p) := by
  trans (1 - κ) * primitive 1 0 ?_ ((q, p.2), p.1)
  swap
  rw [primitive_eq_scale_mul_factor, activation_flat_form one_pos]
  unfold scale parameterFactor
  have := stepDenominator_pos 1 p.1
  field_simp
  rfl
  unfold ParametricFlatFactor.primitive FlatPrimitive.primitive
  rw [← integral_const_mul]
  apply integral_congr
  intro t _
  grind [activation_flat_form, integrand]
def rescale (F : Field) (q : ScaledPoint) :=
  F (q.1.2 * q.2.1, q.2.2)
def scaledDistance (q : ScaledPoint) :=
  q.1.2 * q.2.1 * activation 1 q.1.1 q.2.1
theorem activation_scaled (hT : T ≠ 0) κ u :
    activation T κ (T * u) = activation 1 κ u := by
  unfold activation
  grind
theorem primitive_rescaled :
    primitive F (T * u, η) = T * primitive (fun p ↦ F (T * p.1, p.2)) (u, η) := by
  grind [primitive_eq_mul_average, average]
section
variable (F)
def controlledErrorFactor q :=
  -parameterFactor (rescale $ radialPartial F) q
def controlledValue  q :=
  rescale F q + scaledDistance q * controlledErrorFactor F q
end
variable (hF : SmOn F lD)
include hF
theorem rescale_smooth :
    SmOn (rescale F) sD :=
  hF.comp (by fun_prop) fun _ hp ↦ lmem hp.2.2
theorem controlledErrorFactor_smooth :
    SmOn (controlledErrorFactor F) sD :=
  (parameterFactor_smooth $ rescale_smooth $ radialPartial_smooth hF).neg
theorem controlledValue_eq (hT : T ≠ 0) (heta : η ∈ parameterInterval) :
    controlledValue F ((κ, T), u, η) = controlled T κ F (T * u, η) := by
  have := @parameterFactor_identity κ (rescale $ radialPartial F) (u, η)
  rw [controlled_sub hF heta, primitive_rescaled]
  unfold controlledValue scaledDistance controlledErrorFactor
  grind [rescale, activation_scaled]
end ActivationBounds
-- === NavierStokes.ActivationStocks ===
namespace ActivationStocks
open ReferencePath StressActivation StressAlgebra ActivationBounds FromReference RadialDomain NaturalAxisRange Profiles
section
variable (h X η)
def massFlux M Metaq :=
  X - 2 * D h * η * M - d η * Metaq
def angularRemainder I Ieta J Jeta :=
  (1 - h) * I - D h * η * Ieta - d η * Jeta +
    2 * (h - D h) * η * J
def stockOne f M Metaq I Ieta J Jeta :=
  (-massFlux h X η M Metaq + angularRemainder h η I Ieta J Jeta / (2 * X * f)) /
    L h η
def stockTwo f U M Metaq S Seta P Peta :=
  (-massFlux h X η M Metaq * U + D h * (M - η * Metaq) +
    4 * h * η * S - d η * Seta +
    X * (4 * A h * η * P - d η * Peta)) /
      (L h η * sqrt (2 * X) * f)
end
variable {D} {p : Point}
local instance instASBBf : CoeFun (Profiles D) fun _ ↦ Field := ⟨f⟩
section
variable (P : Profiles D) (h) (hp : p ∈ carrier D)
def profileStockOne
    p := p.1 * angularLag P h p / L h p.2
def profileStockTwo
    p := p.1 * axialLag P h p / (L h p.2 * E P p)
variable (X0)
def logViewOne (f : Field) (H : HistoryRow → Field) (p : Point) :=
  stockOne h (radius X0 p.1) p.2 (f p) (H .mass p) (partialEta (H .mass) p)
    (H .angular p) (partialEta (H .angular) p) (H .transport p) $ partialEta (H .transport) p
def logViewTwo (f U : Field) (H : HistoryRow → Field) (p : Point) :=
  stockTwo h (radius X0 p.1) p.2 (f p) (U p) (H .mass p) (partialEta (H .mass) p)
    (H .energy p) (partialEta (H .energy) p) (H .pressure p) $ partialEta (H .pressure) p
include hp
theorem profile_massFlux :
    p.1 * W P h p = massFlux h p.1 p.2 (M P p) (parameterPartial P.M p) := by
  simp_all [XW_eq_histories, ← parameterPartial_primitive P.U_smooth]
  rfl
theorem profileStockOne_eq (hX : p.1 ≠ 0) (hf : P p ≠ 0) :
    profileStockOne P h p = stockOne h p.1 p.2 (P p)
      (M P p) (parameterPartial P.M p) (I P p) (parameterPartial P.I p)
      (J P p) (parameterPartial P.J p) := by
  simp_all [profileStockOne, angularLag_integrated, stockOne, ← profile_massFlux]
  unfold Profiles.H angularRemainder axialExponent coordinateFactor NaturalAxisData.D d
  field_simp
theorem profileStockTwo_eq (hX : 0 < p.1) :
    profileStockTwo P h p = stockTwo h p.1 p.2 (P p) (U P p)
      (M P p) (parameterPartial P.M p) (S P p) (parameterPartial P.S p)
      (pressure P p) (parameterPartial P.pressure p) := by
  simp_all only [profileStockTwo, axialLag_integrated, stockTwo, ← profile_massFlux]
  unfold E axialExponent velocityExponent coordinateFactor NaturalAxisData.D A d
  grind
end
attribute [local simp] radius logViewOne logViewTwo partialEta ne_of_gt profileHistory_eq_initial_add_primitive profileStockOne_eq profileStockTwo_eq controlledValue_eq
attribute [local simp ←] controlledValue.eq_1
variable {E} (P : Profiles D) (Q : Profiles E)
theorem profileHistory_congr_across {r X η} (hX : 0 < X) (h0 : profileInitial P r η = profileInitial Q r η) (hf : ∀ x ∈ Icc 0 X, P (x, η) = Q (x, η)) (hu : ∀ x ∈ Icc 0 X, U P (x, η) = U Q (x, η)) :
    profileHistory P r (X, η) = profileHistory Q r (X, η) := by
  simp
  congr 1
  apply integral_congr
  intro x hx
  simp_all [profileDensity, le_of_lt]
theorem profiles_stocks_congr h {J} (hJ : IsOpen J) {X η} (heta : η ∈ J)
    (hp : (X, η) ∈ carrier D) (hq : (X, η) ∈ carrier E) (hX : 0 < X)
    (hf : P (X, η) = Q (X, η)) (hfne : 0 < Q (X, η))
    (hu : U P (X, η) = U Q (X, η))
    (hH : ∀ r ξ, ξ ∈ J → profileHistory P r (X, ξ) = profileHistory Q r (X, ξ)) :
    profileStockOne P h (X, η) = profileStockOne Q h (X, η) ∧
      profileStockTwo P h (X, η) = profileStockTwo Q h (X, η) := by
  have hD r := (parameterPartial_hasDerivAt  (profileHistory_smooth P r) hp).unique $ (parameterPartial_hasDerivAt  (profileHistory_smooth Q r) hq).congr_of_eventuallyEq $ eventuallyEq_of_mem (hJ.mem_nhds heta) $ hH r
  simp_all [← profileHistory.eq_1, ← profileHistory.eq_2, ← profileHistory.eq_3, ← profileHistory.eq_4, ← profileHistory.eq_5]
namespace FromReference
open Input
variable (N : Input) {δ} (hdq : 0 < δ) (hdT : 2 * δ < rampLimit) (P0 : Rfn) (hP0 : Sm P0)
def initial r η :=
  profileHistory (histories N hdq hdT P0 hP0) r (N, η)
theorem initial_smooth r :
    SmOn (initial N hdq hdT P0 hP0 r) parameterInterval :=
  (profileHistory_smooth _ r).comp (by fun_prop) fun _ ↦ by simpa using log_radius_mem N 0
theorem stocks_logView_of_pullback (P : Profiles N.radialDomain) {fa ua}
    h y (heta : η ∈ parameterInterval) (hfne : 0 < fa (y, η))
    (hp0 : pressure0 P = P0)
    (hfu : ∀ {q}, q.1 ≤ endpoint N → P q = refF N δ q ∧ U P q = refU N δ q)
    (hfp : ∀ t {ξ}, ξ ∈ parameterInterval → P (radius N t, ξ) = fa (t, ξ))
    (hup : ∀ t {ξ}, ξ ∈ parameterInterval → U P (radius N t, ξ) = ua (t, ξ)) :
    let H := logHistory N (initial N hdq hdT P0 hP0) fa ua
    profileStockOne P h (radius N y, η) = logViewOne h N fa H (y, η) ∧
      profileStockTwo P h (radius N y, η) = logViewTwo h N fa ua H (y, η) := by
  intro H
  have hmem := log_radius_mem N y heta
  have hH r ξ (hxi : ξ ∈ parameterInterval) : H r (y, ξ) = profileHistory P r (radius N y, ξ) := by
    simp only [H, logHistory, primitive, logDensity, initial, ← hfp, ← hup, hxi]
    rw [← profileHistory_congr_across P _ N.endpoint_pos (hp0 ▸ rfl) (fun x hx ↦ (hfu hx.2).1) fun x hx ↦ (hfu hx.2).2]
    erw [integral_eq_sub_of_hasDerivAt (f := (fun x ↦ primitive _ (x, ξ)) ∘ radius _) (fun t _ ↦ (primitive_hasDerivAt (profileDensity_smooth P r) $ log_radius_mem N t hxi).scomp t $ (hasDerivAt_exp t).const_mul _) $ ((continuous_const.mul continuous_exp).mul $ (profileDensity_smooth P r).continuousOn.comp_continuous (by
      unfold radius
      fun_prop) (log_radius_mem N · hxi)).intervalIntegrable 0 y]
    simp
  have hd r := (eventuallyEq_of_mem (parameterInterval_open.mem_nhds heta) $ hH r).deriv_eq.trans (parameterPartial_hasDerivAt (profileHistory_smooth P r) hmem).deriv
  simp_all [rpos, profileHistory]
end FromReference
theorem exists_log_stock_factors h (hX0 : 0 < X0) {L U : Field} (hL : SmOn L lD) (hU : SmOn U lD) (hi : ∀ r, SmOn (initial r) parameterInterval) (hsmall : SmallParameters h j) :
    ∃ P Q,
      SmOn P sD ∧ SmOn Q sD ∧
      ∀ T ≠ 0, ∀ κ u, ∀ η ∈ parameterInterval, let q := ((κ, T), u, η)
        let x := (T * u, η)
        let f := activatedAngular T κ L
        let Ha := logHistory X0 initial f $ controlled T κ U
        let H := logHistory X0 initial (referenceAngular L) U
        logViewOne h X0 f Ha x - logViewOne h X0 (referenceAngular L) H x = scaledDistance q * P q ∧
        logViewTwo h X0 f (controlled T κ U) Ha x - logViewTwo h X0 (referenceAngular L) U H x = scaledDistance q * Q q := by
  let H := logHistory X0 initial (referenceAngular L) U
  have hO : IsOpen sD := isOpen_univ.prod $ isOpen_univ.prod parameterInterval_open
  have segment_factor {G} (hG : ∀ q ∈ sD, ∀ s, SmAt G (q, s)) : ∃ H, SmOn H sD ∧ ∀ q ∈ sD, G (q, scaledDistance q) - G (q, 0) = scaledDistance q * H q := by
    clear hL hU hi
    use fun q ↦ ∫ t in 0..1, fderiv ℝ G (q, t * scaledDistance q) (0, 1), contDiffOn_intervalIntegral_of_smoothAt hO zero_le_one fun q hq t _ ↦ by
      unfold SmAt scaledDistance activation
      fun_prop
    intro q hq
    rw [mul_integral_comp_mul_right (f := fun s ↦ fderiv ℝ G _ _), zero_mul, one_mul]
    exact .symm $ integral_eq_sub_of_hasDerivAt (fun s _ ↦ ((hG q hq s).diffAt.hasFDerivAt.comp s $ hasFDerivAt_prodMk_right q s).hasDerivAt) $ (contDiff_iff_contDiffAt.2 fun s ↦ by fun_prop : ContDiff ℝ ∞ _).continuous.intervalIntegrable _ _
  have hR {F q} (hF : SmOn F lD) (hq : q ∈ sD) := (rescale_smooth hF).contDiffAt_open hO hq
  have hC {F q} (hF : SmOn F lD) (hq : q ∈ sD) := (controlledErrorFactor_smooth hF).contDiffAt_open hO hq
  let V F z := rescale F (Prod.fst z) + z.2 * controlledErrorFactor F z.1
  have hist r : ∃ F, SmOn F sD ∧ ∀ T ≠ 0, ∀ κ u, ∀ η ∈ parameterInterval, let q := ((κ, T), u, η)
      logHistory X0 initial (activatedAngular T κ L) (controlled T κ U) r (T * u, η) = rescale (H r) q + scaledDistance q * F q := by
    choose E hE he using segment_factor (G := fun z ↦ rescale (logDensity X0 (fun _ ↦ exp $ V L z) (fun _ ↦ V U z) r) z.1) fun q hq s ↦ by
      cases r
      all_goals
        unfold rescale logDensity radius radialDensity SmAt
        fun_prop
    let B q := E q * (q.1.2 * q.2.1)
    use parameterFactor B, parameterFactor_smooth $ hE.mul $ by fun_prop
    intro T hT κ u η heta
    simp [← sub_eq_iff_eq_add', rescale, H, logHistory]
    calc _ = primitive (_ - _) _ :=
          .symm $ integral_sub (radial_slice_intervalIntegrable  (logDensity_smooth X0 (controlled_smooth hL).exp (controlled_smooth hU) r) $ lmem heta) $ radial_slice_intervalIntegrable  (logDensity_smooth X0 hL.exp hU r) $ lmem heta
      _ = T * primitive (fun p ↦ activation 1 κ _ * B _) _ := by
          rw [primitive_rescaled]
          congr 1
          apply integral_congr
          intro v _
          specialize he ((κ, T), v, η) ⟨trivial, trivial, heta⟩
          simp [V, *] at he
          apply he.trans
          unfold scaledDistance
          ring
      _ = _ := by
        rw [parameterFactor_identity]
        unfold scaledDistance
        ring
  choose F hF hFe using hist
  let A (z : ScaledPoint × ℝ) r (p : Point) := (fun w ↦ rescale (H r) w + z.2 * F r w) (z.1.1, z.1.2.1, p.2)
  have key q (hq : q ∈ sD) s :
      SmAt (fun z ↦ (rescale (logViewOne h X0 (fun _ ↦ exp $ V L z) $ A z) z.1, rescale (logViewTwo h X0 (fun _ ↦ exp $ V L z) (fun _ ↦ V U z) $ A z) z.1)) (q, s) := by
    have := NaturalAxisCoefficients.L_pos_on_window (ofSmall hsmall) $ Ioo_subset_Icc_self hq.2.2
    have := fun r ↦ hR (((hi r).comp contDiffOn_snd fun _ ↦ And.right).add $ primitive_smooth  $ logDensity_smooth X0 hL.exp hU r) hq
    have := fun r ↦ (hF r).contDiffAt_open hO hq
    unfold rescale logViewOne logViewTwo partialEta deriv radius stockOne stockTwo massFlux angularRemainder d NaturalAxisData.L SmAt
    fun_prop (disch := positivity)
  choose P hP hp using segment_factor (key · · · |>.fst)
  choose Q hQ hq using segment_factor (key · · · |>.snd)
  use P, Q, hP, hQ
  intro T hT κ u η heta q
  have eB r : partialEta (A (q, scaledDistance q) r) (T * u, η) = _ :=
    (eventuallyEq_of_mem (parameterInterval_open.mem_nhds heta) $ hFe r T hT κ u).deriv_eq.symm
  simp only [rescale] at hp hq
  specialize hp q ⟨trivial, trivial, heta⟩
  specialize hq q ⟨trivial, trivial, heta⟩
  simp [↓eB, A, ← hFe, hT, heta, V, q, hL, hU] at *
  tauto
def naturalDomain (Λ : ℝ) : RadialDomain := ⟨
  domain Λ,
  domain_isOpen Λ,
  fun p hp _ ht ↦ domain_segment hp $ (convex_uIcc 0 p.1).smul_mem_of_zero_mem left_mem_uIcc right_mem_uIcc ht⟩
variable {h j σ Λ C P0} {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0} (F : ProfileFamily d Λ C) (hP0 : Sm P0)
def naturalHistories : Profiles (naturalDomain Λ) := ⟨
  F.f,
  F.U,
  F.natural.f_smooth,
  F.natural.U_smooth,
  P0,
  fun _ _ ↦ hP0.contDiffAt⟩
variable (hp : p ∈ domain Λ)
include hp
theorem parameterPartial_natural_field {A} (hG : SmOn G $ domain Λ) (he : ∀ {q}, q ∈ domain Λ → A q = G q) : parameterPartial A p = partialEta G p := by
  rw [parameterPartial, (eventuallyEq_of_mem (dmn hp) fun _ ↦ he).fderiv_eq]
  exact ReferenceJetBounds.parameterPartial_eq_partialEta $ hG.contDiffAt $ dmn hp
theorem naturalHistories_average :
    (naturalHistories F hP0).Ubar p = F.Ubar p := by
  unfold Ubar
  by_cases hx : p.1 = 0
  rw [show p = (0, p.2) by aesop, average_at_axis]
  exact (F.natural.U_axis _ hp.2).trans (F.natural.average_axis _ hp.2).symm
  rw [← mul_right_inj' hx, ← primitive_eq_mul_average]
  exact .symm $ F.natural.average_integral p hp
theorem naturalHistories_pressure :
    (naturalHistories F hP0).pressure p = F.Pi p :=
  eq_sub_iff_add_eq'.1 (F.natural.pressure_integral p hp).symm
theorem naturalHistories_W :
    (naturalHistories F hP0).W h p = transportW h F.Ubar p := by
  rw [W_formula _ h hp, naturalHistories_average F hP0 hp,
    parameterPartial_natural_field hp F.natural.average_smooth $ naturalHistories_average F hP0]
  rfl
end ActivationStocks
end NavierStokes
namespace NavierStokes
open Filter Function Set ActivationBounds AxisEvaluation ConeAlgebra Metric NaturalProfile Real ReferenceJetBounds intervalIntegral
-- === NavierStokes.ReferenceBounds ===
section
open NaturalEntrance ProfileHistories ReferencePath StressAlgebra StressActivation ActivationStocks
open NaturalAxisCoefficients hiding Field
attribute [local instance] instPHCarrier ActivationStocks.instASBBf
namespace ReferenceBounds
open NaturalAxisData NaturalAxisRange RadialDomain
abbrev BoundedJets B := closedBall (0 : Fin 5 → ℝ) B
instance (B) : CompactSpace (BoundedJets B) :=
  inferInstance
def qRemainder h j σ (p : Point) θ
    (v : Fin 5 → ℝ) t r :=
  -(W h j p.2 - t * (2 * D h * p.2 * v 2 + d p.2 * v 3)) * (1 + θ * p.1 * r / (1 / 8 ⊔ v 0)) - h * (1 - 2 * p.2 * (U j p.2 + t * v 1)) -
    (H h j p.2 + t * d p.2 * v 1) * v 4 - d p.2 * v 1 * realGradient h j σ p.2
def nModel h j (P0 : Rfn) {B} (p : uIcc1 × BoundedJets B) (z : Fin 4 → ℝ) :=
  let η := p.1.val
  let v := p.2.val
  let t := z 0
  let U := U j η + t * v 0
  show ℝ from -(W h j η - t * (2 * D h * η * v 2 + d η * v 3)) * t * v 4 - A h * (1 - 2 * η * U) * U -
    (D h * η + d η * U) * (4 + t * v 1) -
    d η * (deriv P0 η + z 2) +
    4 * A h * η * (P0 η + z 1) + 2 * η * z 3
variable {D K P0} (P : Profiles D)
def logSlope p :=
  1 + p.1 * radialPartial P p / P p
section
variable (h) (p : Point)
open Profiles
def sourceQ :=
  -W P h p * logSlope P p - h * (1 - 2 * p.2 * U P p) -
    (axialExponent h * p.2 + coordinateFactor p.2 * U P p) *
      (parameterPartial P p / P p)
def p1 :=
  p.1 * angularLag P h p / L h p.2
def ns :=
  axialLag P h p / L h p.2
def p2 := p.1 * ns P h p / E P p
def qJets (j σ h Λ φ : ℝ) (p : Point) : Fin 5 → ℝ :=
  ![φ, Λ * (U P p - U j p.2),
    Λ * (Ubar P p - U j p.2),
    Λ * (average (parameterPartial P.U) p - 4),
    parameterPartial P p / P p - Λ * realGradient h j σ p.2]
def pressureJets (Λ : ℝ) (p : Point) : Fin 4 → ℝ :=
  ![1 / Λ, pressure P p - pressure0 P p.2,
    parameterPartial P.pressure p - deriv P.pressure0 p.2,
    p.1 * P p ^ 2]
variable {p} (hp : p ∈ carrier D)
theorem p1_primitive (hX : p.1 ≠ 0) h :
    p1 P h p = primitive (angularSource P h) p /
      (L h p.2 * H P p) := by
  unfold p1 angularLag
  grind
include hp
theorem H_radialPartial :
    radialPartial P.H p = 2 * P p + 2 * p.1 * radialPartial P p := by
  simpa using (radialPartial_hasDerivAt  P.H_smooth hp).unique $ (hasDerivAt_const_mul 2).mul $ radialPartial_hasDerivAt  P.f_smooth hp
theorem angularSource_eq (hf : P p ≠ 0) h :
    angularSource P h p = H P p * sourceQ P h p := by
  simp_all [Profiles.angularSource, H_radialPartial, parameterPartial_H]
  unfold StressAlgebra.angularSource sourceQ logSlope Profiles.H
  field_simp
theorem parameterPartial_square :
    parameterPartial (P · ^ 2) p = 2 * P p * parameterPartial P p := (parameterPartial_hasDerivAt  (P.f_smooth.pow 2) hp).unique
    $ by simpa using
      (parameterPartial_hasDerivAt P.f_smooth hp).fun_pow 2
theorem p1_equation (hX : 0 < p.1)
    (hf : P p ≠ 0) h :
    p.1 * deriv (fun x ↦ p1 P h (x, p.2)) p.1 + logSlope P p * p1 P h p =
      p.1 * sourceQ P h p / L h p.2 := by
  have := ne_of_gt hX
  unfold p1
  rw [(((hasDerivAt_id' _).fun_mul $ angularLag_hasDerivAt P h hp this hf).div_const $ L h _).deriv, angularSource_eq P hp hf, H_radialPartial P hp]
  unfold angularLag logSlope Profiles.H
  grind
end
abbrev SourceParameter B :=
  entranceSet × (Icc (0 : ℝ) 1 × BoundedJets B)
theorem qRemainder_continuous h j (hsigma : 0 < σ) :
    Continuous fun z : ((Point × ℝ) × (Fin 5 → ℝ)) × R2 ↦
      qRemainder h j σ z.1.1.1 z.1.1.2 z.1.2 z.2.1 z.2.2 := by
  have := realGradient_continuous h j hsigma
  unfold qRemainder W H U d
  fun_prop (disch := grind)
theorem qModel_uniform_lower (v : CoefficientFamily h j σ P0) (hsmall : SmallParameters h j) (hsigma : 0 < σ) B (hK : 0 ≤ K) :
    ∃ M, ∀ Λ, M ≤ Λ → ∀ p : SourceParameter B,
      ∀ e, abs e ≤ K / Λ → let η := p.1.val.2
        47 / 50 * L h η * Λ *
            chi h j σ η + 12 / 5 <
          L h η * Λ * chi h j σ η +
            qRemainder h j σ p.1 p.2.1 p.2.2 (1 / Λ) (sourceJets v.epsilon_pos (referencePair v) p.1 1 + e) := by
  have hc := (qRemainder_continuous h j hsigma).comp (f := fun p : SourceParameter B × R2 ↦ (((↑p.1.1, ↑p.1.2.1), ↑p.1.2.2),
      p.2.1, sourceJets v.epsilon_pos _ _ 1 + p.2.2)) $ by
      have := (sourceJets_continuous v.epsilon_pos $ referencePair v).comp $ continuous_fst.comp $ continuous_fst (X := SourceParameter B) (Y := R2)
      fun_prop
  have := chi_continuous h j hsigma
  choose M0 hM0 hmain using compact_absorption (fun p ↦ 3 / 50 * L h p.1.val.2 * chi h j σ p.1.val.2) _
    (by unfold L
        fun_prop) (hc.comp $ .prodMk_left 0)
    (fun p ↦ mul_nonneg (by linarith [L_pos hsmall p.1.2.2]) (chi_bounds h j hsigma _).1) _ fun p hz ↦ by
      simp [ne_of_gt $ L_pos hsmall p.1.2.2] at hz
      simpa [qRemainder, reference_phiY_zero v _ hz, chi_zero_imp_H_zero h j hsigma hz, gradient_zero_of_chi_zero h j hsigma hz] using base_source_lower hsmall p.1.2.2
  choose δ hdelta hpert using compact_small_perturbation _ hc one_half_pos
  use M0 ⊔ (2 + K) / δ
  intro Λ hLam p e he
  simp [div_le_iff₀ hdelta] at hLam
  have hLam0 := lt_of_lt_of_le hM0 hLam.1
  field_simp at he
  grind [hmain Λ hLam.1 p, hpert p (1 / Λ, e) $ by
    simp [abs_of_pos hLam0]
    field_simp
    constructor
    all_goals nlinarith]
theorem average_error_bound (hF : SmOn F $ carrier D)
    {p} (hp : p ∈ carrier D) {Λ b B}
    (hbound : ∀ t ∈ Icc 0 1, |Λ * (F (t * p.1, p.2) - b)| ≤ B) :
    |Λ * (average F p - b)| ≤ B := by
  have := integral_norm_bound zero_le_one (hbound · $ Ioc_subset_Icc_self ·)
  rw [integral_const_mul, integral_sub ((hF.continuousOn.comp' (by fun_prop) $ scale_mem D p hp).intervalIntegrable_of_Icc zero_le_one)
        intervalIntegrable_const] at this
  simp_all [average]
theorem sourceQ_model h j σ (hLam : Λ ≠ 0)
    (hphi : 1 / 8 ≤ φ) p
    (hrad : p.1 * radialPartial P p / P p = θ * Y * r / φ) :
    sourceQ P h p = L h p.2 * Λ * chi h j σ p.2 +
      qRemainder h j σ (Y, p.2) θ (qJets P j σ h Λ φ p) (1 / Λ) r := by
  have := gradient_identity h j σ
  unfold sourceQ logSlope Profiles.W qRemainder qJets W H NaturalAxisData.D d axialExponent coordinateFactor at *
  simp at *
  grind
variable {h j σ Λ C} {d : AnalyticInputs h j σ P0}
open Input in
theorem reference_antitone (E : EntranceProfile d Λ C) (hLam : 0 < Λ) (hdelta : 0 < δ) (hdeltaT : 2 * δ < rampLimit) (hP0 : Sm P0) (heta : η ∈ uIcc1) :
    AntitoneOn (fun X ↦ histories (referenceInput E.profile hLam) hdelta hdeltaT P0 hP0 (X, η)) $ Ici 0 := by
  let N := referenceInput E.profile hLam
  have hp {X} (hx : 0 ≤ X) := reference_mem N (p := (_, η)) hx heta
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) ((radial_slice_continuous (Profiles.f_smooth _) η).mono fun _ ↦ hp)
    fun X hx ↦ (radialPartial_hasDerivAt (Profiles.f_smooth _) $ hp $ interior_subset hx).hasDerivWithinAt
  intro X hX
  simp at hX
  refine nonpos_of_mul_nonpos_right (le_of_le_of_eq ((div_le_iff₀ $ by grind [refF_pos]).1 $ le_of_eq_of_le (spec_slope N hdelta hdeltaT (original_interval_interior heta) hX).1 ?_) $ zero_mul _) hX
  by_cases ht : logTime N X < rampLimit
  have hen := logtime_entrance N (p := (X, η)) hX heta ht
  have hn := E.slope_positive _ hen hX
  rw [NaturalEntrance.p1, ← radialPartial_eq_partialY (F := E.profile.family.f) $ E.profile.family.natural.f_smooth.contDiffAt $ dmn $ entrance_mem_strip hen] at hn
  apply mul_nonpos_of_nonneg_of_nonpos slopeCutoff_mem.1
  simp [N, ofNatural]
  grind
  simp [slopeCutoff_zero hdelta $ by linarith]
theorem integral_abs_le (hX : X ∈ Icc 0 110) {f : Rfn} (hf

 : ∀ t ∈ Icc 0 X, |f t| ≤ K) :
    |∫ t in 0..X, f t| ≤ K * 110 :=
  by nlinarith [integral_norm_bound hX.1 (hf · $ Ioc_subset_Icc_self ·), hX.2, abs_nonneg $ f 0, hf 0 $ by grind]
open Profiles in
theorem pressureJets_small (P : Profiles D) (hp : p ∈ carrier D)
    (hX : p.1 ∈ Icc 0 110) (heps : 0 < ε)
    (hLam : 1 + 1 / ε ≤ Λ) (hC : 1 + 220 * K ^ 2 / ε ≤ C)
    (hf : ∀ s ∈ Icc 0 p.1, |P (s, p.2)| ≤ K / C)
    (hfeta : ∀ s ∈ Icc 0 p.1, |parameterPartial P (s, p.2)| ≤ K / C) :
    ‖pressureJets P Λ p‖ < ε := by
  field_simp at hC
  have : 220 * (K / C) ^ 2 < ε := by
    have : 0 < C := by nlinarith
    field_simp
    nlinarith
  rw [pi_norm_lt_iff heps]
  intro i
  fin_cases i
  all_goals simp [pressureJets, pressure, parameterPartial_pressure P hp, parameterPartial_primitive  (P.f_smooth.pow 2) hp, abs_of_nonneg hX.1]
  apply inv_lt_of_inv_lt₀ heps
  grind
  all_goals try (refine lt_of_le_of_lt (integral_abs_le hX (K := 2 * _ ^ 2) fun s hs ↦ ?_) $ by linarith
                 simp only [parameterPartial_square P $ segment_mem D hp $ uIcc_of_le hX.1 ▸ hs, abs_mul, abs_pow]
                 nlinarith [hf s hs, hfeta s hs, abs_nonneg $ P (s, p.2)])
  nlinarith [hf _ ⟨hX.1, le_rfl⟩, abs_nonneg $ P p, hX.2, sq_abs $ P p]
theorem normalized_history_bounds {P : Profiles D} (hU : ∀ p ∈ holdSet, |Λ * (P.U p - U j p.2)| ≤ B) (hUeta : ∀ p ∈ holdSet, |Λ * (parameterPartial P.U p - 4)| ≤ B) (hp : p ∈ holdSet) (hpD : p ∈ carrier D) :
    |Λ * (P.Ubar p - U j p.2)| ≤ B ∧
      |Λ * (average (parameterPartial P.U) p - 4)| ≤ B := by
  use average_error_bound P.U_smooth hpD fun _ ht ↦ hU _ ?_, average_error_bound (parameterPartial_smooth P.U_smooth) hpD fun _ ht ↦ hUeta _ ?_
  all_goals exact ⟨(convex_Icc 0 110).smul_mem_of_zero_mem (by norm_num) hp.1 ht, hp.2⟩
end ReferenceBounds

-- === NavierStokes.ActivationCone ===
namespace ActivationCone
open NaturalAxisData FromReference Input
def inverseRelativeError L q :=
  -controlledErrorFactor L q *
    meanExp (-scaledDistance q * controlledErrorFactor L q)
section
variable {L : Point → ℝ} (hL : SmOn L lD)
include hL
theorem reference_smooth (hX0 : 0 < X0) (hU : SmOn χ lD) :
    SmOn (referenceP1 L) lD ∧ SmOn (referenceP2 X0 L χ) lD := by
  use contDiffOn_const.mul $ radialPartial_smooth hL
  have := radialPartial_smooth hU
  unfold referenceP2 velocity referenceAngular radius SmOn at *
  fun_prop (disch :=
    intros
    positivity)
theorem inverseRelativeError_smooth :
    SmOn (inverseRelativeError L) sD := by
  have := controlledErrorFactor_smooth hL
  have := meanExp_smooth
  unfold inverseRelativeError scaledDistance activation SmOn at *
  fun_prop
end
theorem inverse_relative_scaled_factor (hT : T ≠ 0) κ {L}
    (hL : SmOn L lD) u (hetaq2 : η ∈ parameterInterval) :
    referenceAngular L (T * u, η) / activatedAngular T κ L (T * u, η) - 1 =
      scaledDistance ((κ, T), u, η) * inverseRelativeError L ((κ, T), u, η) := by
  rw [referenceAngular, activatedAngular, ← exp_sub, ← controlledValue_eq hL hT hetaq2, exp_sub_one]
  unfold controlledValue rescale inverseRelativeError
  ring
section
variable (p q t : ℝ)
def stockProjection := p + q * t
def stockCross := q - p * t
end
def comparisonConstant (M : ℝ) := M + M * M * (1 + M) + M * M
attribute [local simp] naturalHistories transportH D NaturalAxisData.d axialExponent coordinateFactor ProfileFamily.f ProfileFamily.U ProfileFamily.Ubar ProfileFamily.Pi Profiles.H velocityExponent A dist_eq referenceAngular activatedAngular damping controlledValue rescale scaledDistance p1 p2 angularVelocity ns Profiles.E coneSize logTime_radius comparisonConstant angularSource axialSource
theorem cone_comparison_from_stock_bounds {A}
    (hA : 0 < A) (hκ : 0 < κ) (hk2 : κ ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hB : abs B ≤ M) (hBA : |B / A| ≤ M) (hB2A : |B ^ 2 / A| ≤ M)
    (hp : p - A = z * dA) (hq : q - B = z * dB) (hR : R - 1 = z * dR) (hd : abs dA + abs dB + abs dR ≤ M) :
    |stockProjection p q (κ * B * R / (κ * A)) - (A + B ^ 2 / A)| ≤ comparisonConstant M * z ∧
    |κ * A + (κ * B * R) ^ 2 / (κ * A) - κ * (A + B ^ 2 / A)| ≤ comparisonConstant M * z ∧
    |stockCross p q (κ * B * R / (κ * A))| ≤ comparisonConstant M * z := by
  unfold stockProjection stockCross
  choose h1 h2 h3 hM using show abs dA ≤ M ∧ abs dB ≤ M ∧ abs dR ≤ M ∧ 0 ≤ M by grind
  have : abs R ≤ 1 + M := by
    rw [abs_le] at *
    constructor
    all_goals nlinarith
  have : |R + 1| ≤ 2 + M := by grind
  have key {X} Y (hY : abs Y ≤ comparisonConstant M) (h : X = z * Y := by grind) : abs X ≤ comparisonConstant M * z := by
    rw [h, abs_mul, abs_of_nonneg hz]
    nlinarith
  use key (dA + dB * (B / A) * R + B ^ 2 / A * dR) $ le_trans (abs_add_three _ _ _) ?_, key (κ * (B ^ 2 / A) * dR * (R + 1)) ?_ (by
    field_simp
    grind), key (dB + dA * (B / A) * -R + B * -dR) $ le_trans (abs_add_three _ _ _) ?_
  all_goals simp [abs_of_pos hκ]
  gcongr
  apply le_trans (by gcongr : _ ≤ 1 * M * M * _)
  nlinarith
  gcongr
section
variable (h X0 initial L U T κ)
def activatedStockOne :=
  logViewOne h X0 (activatedAngular T κ L)
    $ logHistory X0 initial (activatedAngular T κ L) $ controlled T κ U
def activatedStockTwo :=
  logViewTwo h X0 (activatedAngular T κ L) (controlled T κ U)
    $ logHistory X0 initial (activatedAngular T κ L) $ controlled T κ U
def activatedProjection p :=
  stockProjection (activatedStockOne h X0 initial L U T κ p)
    (activatedStockTwo h X0 initial L U T κ p) $ shearSlope T κ X0 L U p
def activatedCross p :=
  stockCross (activatedStockOne h X0 initial L U T κ p)
    (activatedStockTwo h X0 initial L U T κ p) $ shearSlope T κ X0 L U p
def activatedStress p :=
  (activatedAngular T κ L p * (activatedStockOne h X0 initial L U T κ p - actualP1 T κ L p),
    activatedAngular T κ L p * (activatedStockTwo h X0 initial L U T κ p - actualP2 T κ X0 L U p))
variable (N) {δ} (hd2 : 0 < δ) (hdlim : 2 * δ < rampLimit) {y η} (hy : y ≤ δ) (heta : η ∈ parameterInterval)
include hd2 hdlim hy heta
theorem referenceP1_natural
    :
    referenceP1 (refLog N δ) (y, η) =
      p1 N.f (fromLog N (y, η)) := by
  have hp := emem (by linarith) heta
  rw [referenceP1, (radialPartial_hasDerivAt (refLog_smooth N hd2 hdlim) $ lmem heta).unique $ continuation_hasDerivAt hd2 hdlim N.logF_smooth heta y, slopeCutoff_one hd2 hy, (radialPartial_log N hp).1, radialPartial_eq_partialY $ N.f_smooth.contDiffAt $ dmn $ fromLog_mem N hp]
  dsimp
  ring
theorem referenceP2_natural
    :
    p2 N.f N.U (fromLog N (y, η)) = referenceP2 N (refLog N δ) (refAxial N δ) (y, η) := by
  have hp := emem (by linarith) heta
  rw [referenceP2, (radialPartial_hasDerivAt (refAxial_smooth N hd2 hdlim) $ lmem heta).unique $ continuation_hasDerivAt hd2 hdlim N.logU_smooth heta y, slopeCutoff_one hd2 hy, (radialPartial_log N hp).2, radialPartial_eq_partialY $ N.U_smooth.contDiffAt $ dmn $ fromLog_mem N hp]
  unfold velocity referenceAngular refLog
  rw [continuation_eq_natural hd2 hdlim N.logF_smooth heta hy, logF, exp_log $ fromLog_f_pos N hp]
  unfold p2 ns angularVelocity radius fromLog
  ring
end
variable {P0} {h j σ Λ C : ℝ} {d : AnalyticInputs h j σ P0} (hL2 : 0 < Λ)
theorem stocks_natural (F : ProfileFamily d Λ C) hP0 (hd2 : 0 < δ) (hdlim : 2 * δ < rampLimit) (hy : y ≤ δ) (heta : η ∈ parameterInterval) (hsmall : SmallParameters h j) :
    let N := ofNatural hL2 F
    let p := fromLog N (y, η)
    let P := histories N hd2 hdlim P0 hP0
    let x := (radius N y, η)
    profileStockOne P h x = p1 F.f p ∧ profileStockTwo P h x = p2 F.f F.U p := by
  intro N p P
  have hyT := emem (by linarith) heta
  have hp := fromLog_mem N hyT
  have hX := rpos N y
  have hu := mul_le_mul_of_nonneg_left (exp_monotone hy) N.endpoint_pos.le
  have n := F.natural
  choose e1 e2 using ref_eq_natural N hd2 hdlim (p := p) heta hu
  choose hA hB using profiles_stocks_congr P
    (naturalHistories F hP0) h parameterInterval_open (X := p.1) (η := p.2) heta
    (log_radius_mem N y heta) hp hX e1
    (fromLog_f_pos N hyT) e2 fun r ξ hq ↦
    profileHistory_congr_across _ _ hX rfl
    (fun x hx ↦ (ref_eq_natural N hd2 hdlim hq $ le_trans hx.2 hu).1) fun x hx ↦ (ref_eq_natural N hd2 hdlim hq $ le_trans hx.2 hu).2
  have : 0 < L h p.2 := L_pos_on_window (NaturalAxisRange.ofSmall hsmall) $ Ioo_subset_Icc_self heta
  constructor
  apply hA.trans
  unfold profileStockOne Profiles.angularLag
  rw [primitive, slice_radialDifferential_integral hp 1 (-4 * L h p.2) n.f_smooth fun x hx ↦ by
    have hq := domain_segment hp hx
    have hd := n.f_smooth.contDiffAt $ dmn hq
    have := n.angular_equation _ hq
    rw [Profiles.angularSource, ReferenceBounds.H_radialPartial _ hq, Profiles.parameterPartial_H _ hq, naturalHistories_W F hP0 hq]
    dsimp at *
    grind [radialPartial_eq_partialY, parameterPartial_eq_partialEta]]
  dsimp
  grind
  apply hB.trans
  unfold profileStockTwo Profiles.axialLag
  rw [primitive, slice_radialDifferential_integral hp 0 (-2 * L h p.2) n.U_smooth fun x hx ↦ by
    have hq := domain_segment hp hx
    have hd := n.U_smooth.contDiffAt $ dmn hq
    have := n.axial_equation _ hq
    have := n.pressure_equation _ hq
    rw [Profiles.axialSource, naturalHistories_W F hP0 hq, naturalHistories_pressure F hP0 hq, parameterPartial_natural_field hq n.pressure_smooth $ naturalHistories_pressure F hP0]
    dsimp at *
    grind [radialPartial_eq_partialY, parameterPartial_eq_partialEta hd]]
  dsimp
  grind
theorem natural_reference_bounds (F : EntranceProfile d Λ C)
    {δ} (hd2 : 0 < δ) (hdlim : 2 * δ < rampLimit) :
    let N := ofNatural hL2 F.profile.family
    let A := referenceP1 $ refLog N δ
    let B := referenceP2 N (refLog N δ) $ refAxial N δ
    ∃ τ α M, 0 < τ ∧ τ ≤ δ ∧ 0 < α ∧ 1 ≤ M ∧
      ∀ y ∈ Icc 0 τ, ∀ η ∈ Icc (-1) 1,
        α ≤ A (y, η) ∧ 2 + 1 / 8 < A (y, η) + B (y, η) ^ 2 / A (y, η) ∧
        A (y, η) + B (y, η) ^ 2 / A (y, η) ≤ M ∧
        |B (y, η)| ≤ M ∧ |B (y, η) / A (y, η)| ≤ M ∧ |B (y, η) ^ 2 / A (y, η)| ≤ M := by
  intro N A B
  let D := Icc 0 δ ×ˢ uIcc1
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hsub : D ⊆ lD := prod_mono (subset_univ _) original_interval_interior
  choose hA hB using (reference_smooth (refLog_smooth N hd2 hdlim) N.endpoint_pos $ refAxial_smooth N hd2 hdlim).imp (·.continuousOn.mono hsub) (·.continuousOn.mono hsub)
  have hApos p (hp : p ∈ D) : 0 < A p :=
    have h0 : 0 < (fromLog N p).1 := rpos N _
    lt_of_lt_of_eq (F.slope_positive _ (logtime_entrance N h0 hp.2 $ by
      simp [fromLog]
      grind) h0) (referenceP1_natural N hd2 hdlim hp.1.2 $ original_interval_interior hp.2).symm
  have hne p hp := ne_of_gt $ hApos p hp
  have hQ := (hB.pow 2).div hA hne
  have hR := hA.add hQ
  choose r hr hc using uniformContinuousOn_iff_le.mp (hD.uniformContinuousOn_of_continuous hR) 8⁻¹ $ by norm_num
  choose α ha2 habound using hD.exists_forall_le' hA hApos
  choose M hM using hD.bddAbove_image $ hB.abs.sup $ (hB.div hA hne).abs.sup $ hQ.abs.sup hR
  use δ ⊓ r, α, 1 ⊔ M, by positivity, inf_le_left, ha2, le_sup_left
  intro y hy η heta
  have hp : (y, η) ∈ D := by grind
  have := hM $ mem_image_of_mem _ hp
  have := hc _ hp (0, η) (by grind) $ by
    simp
    grind
  simp at *
  have : 9 / 4 < A (0, η) + B (0, η) ^ 2 / A (0, η) := by
    simp [A, B, referenceP1_natural N hd2 hdlim hd2.le $ original_interval_interior heta,
      ← referenceP2_natural N hd2 hdlim hd2.le $ original_interval_interior heta]
    simpa [fromLog, N, endpoint, ofNatural] using F.cone_margin η heta
  grind
theorem exists_actual_stress_direction {F : ProfileFamily d Λ C} hP0
    (hsmall : SmallParameters h j) {δ} (hd2 : 0 < δ) (hdlim : 2 * δ < rampLimit) (N) (hN : N = ofNatural hL2 F) :
    let L := refLog N δ
    let U := refAxial N δ
    ∃ D : ScaledPoint → ℝ × ℝ,
      ContDiffOn ℝ ∞ D (scaledDomain parameterInterval) ∧
      (∀ κ T η, D ((κ, T), 0, η) =
        (referenceAngular L (0, η) * referenceP1 L (0, η),
          referenceAngular L (0, η) * referenceP2 N L U (0, η))) ∧
      (∀ T, 0 < T → ∀ κ u η, T * u ∈ Icc 0 δ → η ∈ uIcc1 →
        activatedStress h N (initial N hd2 hdlim P0 hP0) L U T κ (T * u, η) =
          (activation 1 κ u * (D ((κ, T), u, η)).1,
            activation 1 κ u * (D ((κ, T), u, η)).2)) ∧
      ∀ T, 0 < T → ∀ κ y η, y ≤ 0 → η ∈ uIcc1 → activatedStress h N (initial N hd2 hdlim P0 hP0) L U T κ (y, η) = 0 := by
  intro L U
  have hL := refLog_smooth N hd2 hdlim
  have hU := refAxial_smooth N hd2 hdlim
  choose dA dB hdA hdB hfactors using exists_log_stock_factors h N.endpoint_pos hL hU
    (initial_smooth _ hd2 hdlim P0 hP0) hsmall
  let D q := exp (controlledValue L q) • ((rescale (referenceP1 L) q, rescale (referenceP2 N L U) q * (1 - (rescale Prod.fst q - scaledDistance q) * inverseRelativeError L q)) + rescale Prod.fst q • (dA q, dB q))
  have key T κ u η (hu : T * u ≤ δ) (heta : η ∈ uIcc1) (hT : T ≠ 0 := by positivity) : activatedStress h N (initial N hd2 hdlim P0 hP0) L U T κ (T * u, η) = activation 1 κ u • D ((κ, T), u, η) := by
    have hetaJ := original_interval_interior heta
    choose hfa hfb using hfactors T hT κ u η hetaJ
    choose hs1 hs2 using stocks_logView_of_pullback N hd2 hdlim P0 hP0 (histories _ hd2 hdlim P0 hP0) h _ hetaJ (exp_pos _) rfl (fun _ ↦ ⟨rfl, rfl⟩) (refF_logPullback _ hd2 hdlim) $ refU_logPullback _ hd2 hdlim
    subst hN
    choose hm1 hm2 using stocks_natural hL2 F hP0 hd2 hdlim hu hetaJ hsmall
    unfold activatedStress activatedStockOne activatedStockTwo
    rw [eq_add_of_sub_eq' hfa, eq_add_of_sub_eq' hfb, ← hs1, ← hs2, hm1.trans (referenceP1_natural _ hd2 hdlim hu hetaJ).symm, hm2.trans $ referenceP2_natural _ hd2 hdlim hu hetaJ, actualP1_eq T κ hL _ hetaJ,
      actualP2_eq T κ hU _ hetaJ, eq_add_of_sub_eq' $ inverse_relative_scaled_factor hT κ hL u hetaJ]
    unfold D
    rw [controlledValue_eq hL hT hetaJ]
    simp [activation_scaled hT]
    grind
  use D
  and_intros
  have := rescale_smooth hL
  have := controlledErrorFactor_smooth hL
  choose h1 h2 using (reference_smooth hL N.endpoint_pos hU).imp rescale_smooth rescale_smooth
  have := inverseRelativeError_smooth hL
  have := rescale_smooth contDiffOn_fst
  unfold D controlledValue scaledDistance activation
  fun_prop
  simp [D]
  exact fun T hT κ u η hu ↦ key T κ u η hu.2
  intro T hT κ y η hy heta
  simpa [mul_div_cancel₀ _ hT.ne', activation_zero one_pos _ $ div_nonpos_of_nonpos_of_nonneg hy hT.le] using key T κ (y / T) η (by
    field_simp
    linarith) heta
end ActivationCone

-- === NavierStokes.TransitionRamp ===
namespace TransitionRamp
open AxisReference ActivationCone SmoothParameterIntegral JetBounds
open Input renaming ofNatural → InputOfNatural
open NaturalAxisData hiding A
open OutgoingSchedule hiding primitive
open Input hiding ofNatural
def step b w y := sigma $ (y - b) / w
theorem step_smooth : Continuous fun t ↦ c * step b w t := by
  unfold step
  fun_prop
theorem step_mem b w y : step b w y ∈ Icc 0 1 :=
  ⟨sigma_nonneg _, sigma_le_one _⟩
theorem step_zero (hw : 0 < w) (hy : y ≤ b) : step b w y = 0 := by
  grind [step, sigma_zero, div_nonpos_iff]
theorem step_one (hw : 0 < w) (hy : b + w ≤ y) : step b w y = 1 := by
  grind [step, sigma_one, le_div_iff₀ hw]
def integrate (initial : Rfn) slope p :=
  initial p.2 + primitive slope p
theorem integrate_hasDerivAt {hJ : IsOpen J} initial {slope}
    (hs : SmOn slope $ logDomain hJ) (he : η ∈ J) :
    HasDerivAt (fun x ↦ integrate initial slope (x, η)) (slope (y, η)) y :=
  (primitive_hasDerivAt hs $ mk_mem_prod trivial he).const_add $ initial η
def baseSlope T κ (stock : Field) p :=
  -(damping T κ p.1 * stock p) / 2
def angularSlope T κ b w1 w2 stock p :=
  (1 - step (b + w1) w2 p.1) * baseSlope T κ stock p -
    2 / 5 * step (b + w1) w2 p.1
def axialSlope T κ b w1 stock p :=
  (1 - step b w1 p.1) * baseSlope T κ stock p
theorem axialSlope_smooth (hs : SmOn stock $ logDomain hJ) :
    SmOn (axialSlope T κ b w1 stock) $ logDomain hJ := by
  unfold axialSlope baseSlope step damping activation SmOn
  fun_prop
theorem angularSlope_smooth (hs : SmOn stock $ logDomain hJ) :
    SmOn (angularSlope T κ b w1 w2 stock) $ logDomain hJ := by
  unfold angularSlope baseSlope step damping activation SmOn
  fun_prop
def logField T κ b w1 w2 initial stock :=
  integrate initial $ angularSlope T κ b w1 w2 stock
def axialField T κ b w1 initial stock :=
  integrate initial $ axialSlope T κ b w1 stock
attribute [local grind] axialSlope angularSlope step_one mem_uIcc step_zero baseSlope referenceP1 damping activation sigma_one
theorem axialField_hold (hw1 : 0 < w1)
    initial (hs : SmOn stock $ logDomain parameterInterval_open)
    (ha : b + w1 ≤ a) (hay : a ≤ y) (heta : η ∈ parameterInterval) :
    axialField T κ b w1 initial stock (y, η) = axialField T κ b w1 initial stock (a, η) := by
  have := integral_eq_sub_of_hasDerivAt (fun t (ht : t ∈ uIcc a y) ↦ (by grind : axialSlope T κ b w1 stock (t, η) = 0) ▸ integrate_hasDerivAt initial (axialSlope_smooth hs) heta)
    intervalIntegrable_const
  simp at this
  unfold axialField
  linarith
structure StockReference (J : Set ℝ) where
  exponent : ℝ
  radius0 : ℝ
  radius0_pos : 0 < radius0
  domain : RadialDomain
  profiles : Profiles domain
  log_mem : ∀ y η, η ∈ J → (radius radius0 y, η) ∈ domain.carrier
  f_pos : ∀ y η, η ∈ J → 0 < profiles (radius radius0 y, η)
  L_ne_zero : ∀ η ∈ J, L exponent η ≠ 0
theorem finite_majorant (v : Nseq) N :
    ∃ B, 1 ≤ B ∧ ∀ n ≤ N, v n ≤ B :=
  finite_prefix_ub v 1 N
namespace StockReference
variable {J} (R : StockReference J)
def chart (p : Point) := (radius R.radius0 p.1, p.2)
def angularStock p :=
  profileStockOne R.profiles R.exponent $ chart R p
def axialStock p :=
  (chart R p).1 * R.profiles.axialLag R.exponent (chart R p) /
    L R.exponent p.2
def initialLog η := log $ profiles R (radius0 R, η)
def initialU η := R.profiles.U (radius0 R, η)
section
variable (hJ : IsOpen J)
attribute [local simp] radius MapsTo
theorem angularStock_smooth :
    SmOn R.angularStock $ logDomain hJ := fun p ⟨_, hp⟩ ↦ ContDiffAt.contDiffWithinAt $ by
  have := R.profiles.angularLag_smoothAt R.exponent (log_mem R p.1 _ hp) (mul_pos R.radius0_pos $ exp_pos _).ne' $ ne_of_gt $ f_pos R _ _ hp
  unfold angularStock profileStockOne chart radius L at *
  fun_prop (disch := exact L_ne_zero R _ hp)
theorem axialStock_smooth :
    SmOn R.axialStock $ logDomain hJ := fun p hp ↦ ContDiffAt.contDiffWithinAt $ by
  have := R.profiles.axialLag_smoothAt R.exponent (log_mem R p.1 _ hp.2) $ ne_of_gt $ mul_pos R.radius0_pos $ exp_pos _
  unfold axialStock chart radius L at *
  fun_prop (disch := exact L_ne_zero R _ hp.2)
theorem initialLog_smooth : SmOn R.initialLog J :=
  (R.profiles.f_smooth.comp (contDiff_prodMk_right _).contDiffOn $ by
    simpa using log_mem R 0).log fun η hx ↦ by simpa using ne_of_gt $ f_pos R 0 η hx
theorem initialU_smooth : SmOn R.initialU J :=
  R.profiles.U_smooth.comp (contDiff_prodMk_right _).contDiffOn $ by
    simpa using log_mem R 0
def bigTime := log $ 100 / radius0 R
def finalTime := log $ 110 / radius0 R
def logAmplitude T κ w1 w2 :=
  logField T κ R.bigTime w1 w2 R.initialLog R.angularStock
def axialVelocity T κ w1 :=
  axialField T κ R.bigTime w1 R.initialU R.axialStock
theorem logAmplitude_smooth T κ w1 w2 :
    SmOn (logAmplitude R T κ w1 w2) $ logDomain hJ :=
  ((initialLog_smooth R).comp contDiffOn_snd mapsTo_snd_prod).add
    $ primitive_smooth $ angularSlope_smooth $ angularStock_smooth R hJ
end
theorem logAmplitude_hold T κ (hJ : IsOpen J) (hw2 : 0 < w2)
    (ha : bigTime R + w1 + w2 ≤ a) (hay : a ≤ y) (he : η ∈ J) :
    logAmplitude R T κ w1 w2 (y, η) = 2 / 5 * (a - y) + logAmplitude R T κ w1 w2 (a, η) := by
  have := integral_eq_sub_of_hasDerivAt (fun t (ht : t ∈ uIcc a y) ↦ (by grind : angularSlope T κ R.bigTime w1 w2 R.angularStock (t, η) = -2 / 5) ▸ integrate_hasDerivAt R.initialLog
    (angularSlope_smooth $ angularStock_smooth R hJ) he) intervalIntegrable_const
  simp at this
  unfold logAmplitude logField
  linarith
theorem axialVelocity_smooth (hJ : IsOpen J) :
    SmOn (axialVelocity R T κ w1) $ logDomain hJ :=
  ((initialU_smooth R).comp contDiffOn_snd mapsTo_snd_prod).add
    $ primitive_smooth $ axialSlope_smooth $ axialStock_smooth R hJ
theorem finalTime_gt_bigTime : bigTime R < finalTime R := by
  have := radius0_pos R
  unfold bigTime finalTime
  gcongr
  norm_num
structure SmallLogControl (K : Set ℝ) (N ε T κ w1 w2) : Prop where
  finish_before : bigTime R + w1 + w2 < finalTime R
  axial_jets : ∀ y ∈ Icc 0 R.finalTime, ∀ η ∈ K, ∀ n ≤ N,
    |iteratedDeriv n (fun ξ ↦ axialVelocity R T κ w1 (y, ξ) - initialU R ξ) η| < ε
  positive_log_jets : ∀ y ∈ Icc 0 R.finalTime, ∀ η ∈ K, ∀ n ≤ N, 0 < n →
    |iteratedDeriv n (fun ξ ↦ logAmplitude R T κ w1 w2 (y, ξ) - initialLog R ξ) η| < ε
  log_value : ∀ y ∈ Icc 0 $ bigTime R + w1 + w2, ∀ η ∈ K,
    |logAmplitude R T κ w1 w2 (y, η) - initialLog R η| < ε
variable (T κ w1)
def logTime X := log $ X / radius0 R
def logPoint (p : Point) := (logTime R p.1, p.2)
def physicalF w2 p :=
  if p.1 ≤ radius0 R then profiles R p else exp $ logAmplitude R T κ w1 w2 $ logPoint R p
def physicalU p :=
  if p.1 ≤ radius0 R then R.profiles.U p else axialVelocity R T κ w1 $ logPoint R p
def endpointU η :=
  axialVelocity R T κ w1 (finalTime R, η)
def endpointLog w2 C η :=
  log C + log 220 / 2 + logAmplitude R T κ w1 w2 (finalTime R, η)
theorem slice_smooth {F : Field} (hF : SmOn F $ logDomain (J := J) hJ) :
    SmOn (fun ξ ↦ F (y, ξ)) J :=
  hF.comp (contDiff_prodMk_right _).contDiffOn fun _ ↦ mk_mem_prod trivial
end StockReference
theorem jet_transfer {η M ε : ℝ}
    (hA : ContDiffAt ℝ ∞ A η) (hB : ContDiffAt ℝ ∞ B η)
    (he : |iteratedDeriv n (fun ξ ↦ A ξ - B ξ) η| ≤ ε)
    (hb : |iteratedDeriv n B η| ≤ M) : |iteratedDeriv n A η| ≤ M + ε := by
  grind [iteratedDeriv_fun_sub (contDiffAt_infty.1 hA n) $ contDiffAt_infty.1 hB n]
open StockReference
open StressActivation.FromReference hiding histories
attribute [local simp] NaturalEntrance.axialField affineProfile pullback mixedSeries_zero FiniteJetBound BoundPrefix histories refF refU angularField angularProfile realAmplitude angularSlope axialSlope baseSlope logField integrate primitive jet
section
variable {h j σ Λ C} {P0} {d : AnalyticInputs h j σ P0} (F : ProfileFamily d Λ C) (hLam : 0 < Λ) (hsmall : SmallParameters h j) {δ : ℝ} (hdelta : 0 < δ) (hdeltaT : 2 * δ < rampLimit) (hP0 : Sm P0)
include hsmall in
theorem L_pos_parameterInterval
    (heta : η ∈ parameterInterval) : 0 < L h η :=
  L_pos_on_window (NaturalAxisRange.ofSmall hsmall) $ Ioo_subset_Icc_self heta
def ofNatural : StockReference parameterInterval := ⟨
  h,
  _,
  endpoint_pos _,
  _,
  histories (InputOfNatural hLam F) hdelta hdeltaT P0 hP0,
  fun y _ ↦ log_radius_mem _ y,
  fun y _ heta ↦ refF_pos _ δ
    (log_radius_mem _ y heta) $ le_of_lt $ rpos _ _,
  fun _ ↦ ne_of_gt ∘ L_pos_parameterInterval hsmall⟩
variable {F hLam hsmall hdelta hdeltaT hP0}
section
variable {T κ w1 w2 : ℝ} (hT : 0 < T) (hb : δ ≤ bigTime (ofNatural F hLam hsmall hdelta hdeltaT hP0)) (hw1 : 0 < w1) (hw2 : 0 < w2)
include hb hw1 hw2
attribute [local simp] ofNatural logPullback radius physicalF physicalU FromReference.f FromReference.U activatedAngular StockReference.logTime Input.logTime initialLog initialU referenceAngular
theorem log_fields_eq_activation T κ (hy : y ≤ δ)
    (he : η ∈ parameterInterval) :
    let R := ofNatural F hLam hsmall hdelta hdeltaT hP0
    let N := InputOfNatural hLam F
    let x := (y, η)
    logAmplitude R T κ w1 w2 x = controlled T κ (refLog N δ) x ∧
    axialVelocity R T κ w1 x = controlled T κ (refAxial N δ) x := by
  intro R N
  constructor
  all_goals refine congrArg₂ (· + ·) ?_ $ integral_congr fun t ht ↦ ?_
  simpa [R] using congrArg log $ refF_logPullback N hdelta hdeltaT 0 he
  swap
  simpa [R] using refU_logPullback N hdelta hdeltaT 0 he
  all_goals
    have ht := le_trans ht.2 $ sup_le hdelta.le hy
    choose hs hs' using stocks_natural hLam F hP0 hdelta hdeltaT ht he hsmall
    have hX := rpos N t
    have : angularStock R (t, η) = _ ∧ axialStock R (t, η) = _ :=
      ⟨hs.trans (referenceP1_natural N hdelta hdeltaT ht he).symm, (div_left_inj' $ ne_of_gt $ mul_pos (by positivity) $ refF_pos N δ (log_radius_mem N t he) hX.le).1 $ (div_div ..).trans $ hs'.trans $ (referenceP2_natural N hdelta hdeltaT ht he).trans $ congrArg (_ / ·) $ congrArg (_ * ·) (refF_logPullback N hdelta hdeltaT t he).symm⟩
    grind
theorem physical_fields_eq_activation (heta : p.2 ∈ parameterInterval)
    (hX : p.1 ≤ InputOfNatural hLam F * exp δ) :
    let R := ofNatural F hLam hsmall hdelta hdeltaT hP0
    let N := InputOfNatural hLam F
    physicalF R T κ w1 w2 p = f N T κ δ p ∧
      physicalU R T κ w1 p = U N T κ δ p :=
  by
  dsimp
  split_ifs
  trivial
  exact (log_fields_eq_activation hb hw1 hw2 _ _ ((logTime_le_iff _ $ by grind [endpoint_pos]).2 hX) heta).imp_left $ congrArg exp
include hT
theorem physical_eq_log ⦃η⦄ (he : η ∈ parameterInterval) ⦃X⦄ (hX : 0 < X) :
    let R := ofNatural F hLam hsmall hdelta hdeltaT hP0
    physicalF R T κ w1 w2 (X, η) = exp (logAmplitude R T κ w1 w2 (logTime R X, η)) ∧
      physicalU R T κ w1 (X, η) = axialVelocity R T κ w1 (logTime R X, η) :=
  by
  dsimp
  split_ifs
  have := log_fields_eq_activation hb hw1 hw2 T κ (le_trans' hdelta.le $ (logTime_le_iff (InputOfNatural hLam F) hX).2 $ by simp_all) he
  have := eq_logtime (InputOfNatural hLam F) hT hdelta hdeltaT κ (p := (X, η)) he hX
  simp_all
  trivial
theorem physicalF_smooth :
    SmOn (physicalF (ofNatural F hLam hsmall hdelta hdeltaT hP0) T κ w1 w2)
      $ radialDomain $ InputOfNatural hLam F :=
  gluedLogtime_smooth _ (logAmplitude_smooth _ parameterInterval_open T κ w1 w2).exp
    ((profiles _).f_smooth.mono inter_subset_left) (physical_eq_log hT hb hw1 hw2 · · |>.1)
    rfl
theorem physicalU_smooth :
    SmOn (physicalU (ofNatural F hLam hsmall hdelta hdeltaT hP0) T κ w1)
      $ radialDomain $ InputOfNatural hLam F :=
  gluedLogtime_smooth _ (axialVelocity_smooth _ parameterInterval_open)
    ((profiles _).U_smooth.mono inter_subset_left) (physical_eq_log hT hb hw1 hw2 · · |>.2)
    rfl
def physicalProfiles : Profiles $ radialDomain $ InputOfNatural hLam F := ⟨
  physicalF (ofNatural F hLam hsmall hdelta hdeltaT hP0) T κ w1 w2,
  physicalU (ofNatural F hLam hsmall hdelta hdeltaT hP0) T κ w1,
  physicalF_smooth hT hb hw1 hw2,
  physicalU_smooth hT hb hw1 hw2,
  P0,
  fun _ _ ↦ hP0.contDiffAt⟩
end
theorem physicalF_positive
    (hp : p ∈ (radialDomain $ InputOfNatural hLam F).carrier) (hX : 0 ≤ p.1) :
    0 < physicalF (ofNatural F hLam hsmall hdelta hdeltaT hP0) T κ w1 w2 p := by
  unfold physicalF
  split_ifs
  exact refF_pos _ δ hp hX
  positivity
theorem exists_joint_small_control N (heps : 0 < ε) :
    let R := ofNatural F hLam hsmall hdelta hdeltaT hP0
    δ ≤ bigTime R → ∃ t > 0, ∀ T ∈ Ioo 0 t,
        SmallLogControl R uIcc1 N ε T T T T ∧ (∀ X ∈ Icc R.radius0 110, ∀ η ∈ uIcc1, ∀ n ≤ N,
    |iteratedDeriv n (fun ξ ↦ physicalU R T T T (X, ξ) - initialU R ξ) η| < ε ∧ (0 < n →
    |iteratedDeriv n (fun ξ ↦ log (physicalF R T T T T (X, ξ)) - initialLog R ξ) η| < ε)) ∧ ∀ X ∈ Icc R.radius0 $ radius R.radius0 $ bigTime R + T + T, ∀ η ∈ uIcc1,
    |log (physicalF R T T T T (X, η)) - initialLog R η| < ε :=
  by
  intro R hb
  let P (stock : Field) M := ∀ n ≤ N, ∀ z ∈ uIcc1 ×ˢ Icc 0 R.finalTime, ‖uncurry (jet (flip $ curry stock) n) z‖ ≤ M
  have sw {G : Field} (hG : SmOn G lD) {ξ} hx t : SmAt (uncurry fun ξ t ↦ G (t, ξ)) (ξ, t) :=
    (hG.contDiffAt_open (logDomain parameterInterval_open).isOpen $ lmem hx).comp (ξ, t) $ contDiffAt_snd.prodMk contDiffAt_fst
  have cs {stock} (hs : SmOn stock lD) :
      ∃ M ≥ 1, P stock M := by
    choose M hM using fun n ↦ (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn fun z hz ↦ (contDiffAt_jet (sw hs (original_interval_interior hz.1) z.2) n).continuousAt.continuousWithinAt
    choose B hB hb using finite_majorant M N
    use B, hB
    exact fun n hn z hz ↦ le_trans (hM n z hz) $ hb n hn
  choose Ma hMa ha using cs $ angularStock_smooth R parameterInterval_open
  choose Mu hMu hu using cs $ axialStock_smooth R parameterInterval_open
  have hM : 0 ≤ Ma + Mu := by linarith
  choose s hs hsM using exists_pos_mul_lt (half_pos heps) $ (Ma + Mu) * (1 + finalTime R)
  exists min s $ min 1 $ min (finalTime R - bigTime R) ε / 4, by simp_all [finalTime_gt_bigTime]
  rintro T ⟨h0, h1⟩
  simp [lt_div_iff₀] at h1
  have fj (b w initial) {slope stock n y η M'}
      (hS : SmOn slope lD)
      (hy : y ∈ Icc 0 R.finalTime) (hz : η ∈ uIcc1) (hn : n ≤ N)
      (hb : P stock M')
      (he : ∀ t, iteratedDeriv n (fun ξ ↦ slope (t, ξ)) η =
        iteratedDeriv n (fun ξ ↦ axialSlope T T b w stock (t, ξ)) η := by intro; rfl)
      (hM' : M' ≤ Ma + Mu := by linarith) :
      |iteratedDeriv n (fun ξ ↦ integrate initial slope (y, ξ) - initial ξ) η| < ε / 2 := by
    have hz' := original_interval_interior hz
    choose hy0 hy1 using hy
    simp [← norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    rw [← iteratedFDerivWithin_of_isOpen n parameterInterval_open hz', ← (intervalTaylor parameterInterval_open hy0 fun ξ hx t _ ↦ sw hS hx t).eq_iteratedFDerivWithin_of_uniqueDiffOn (nat_le_infty n) parameterInterval_open.uniqueDiffOn hz']
    have hF := continuous_iff_continuousAt.2 fun t ↦ (contDiffAt_jet (sw hS hz' t) n).continuousAt.comp' $ continuousAt_const.prodMk continuousAt_id
    have hb' t (ht : t ∈ Ioc 0 y) c (hd : damping T T t ≤ c) : |‖jet (fun ξ t ↦ slope (t, ξ)) n η t‖| ≤ c * (Ma + Mu) := by
      rw [abs_norm]
      have d0 := le_of_lt $ damping_pos T T t $ by grind
      choose s0 s1 using step_mem b w t
      have := le_trans' hM' $ hb n hn (η, t) ⟨hz, by grind⟩
      simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv, he t, abs_of_nonneg, d0, s1, flip] at this ⊢
      exact le_trans (mul_le_of_le_one_left (by positivity) $ by linarith)
        $ by nlinarith
    have hc := le_min h0.le hy0
    grw [norm_integral_le_integral_norm hy0, ← integral_add_adjacent_intervals (hF.norm.intervalIntegrable 0 $ min T y)
      $ hF.norm.intervalIntegrable _ y]
    grind [integral_norm_bound hc fun t ht ↦ hb' t (by grind) 1 $ by unfold damping activation; nlinarith [sigma_nonneg (t / T)],
      integral_norm_bound (min_le_right T y) fun t ht ↦ hb' t (by grind) T $ by grind [one_le_div h0],
      mul_le_mul_of_nonneg_left (min_le_left T y) hM, mul_nonneg (mul_nonneg h0.le hM) hc,
      mul_le_mul_of_nonneg_left (add_le_add h1.1.le $ mul_le_mul h1.1.le hy1 hy0 hs.le) hM]
  have hL : SmallLogControl R uIcc1 N ε T T T T := by
    constructor
    linarith
    intro y hy η he n hn
    exact lt_trans (fj _ _ _ (axialSlope_smooth
        $ axialStock_smooth R parameterInterval_open) hy he hn hu) $ half_lt_self heps
    intro y hy η he n hn hn0
    exact lt_trans (fj (bigTime R + T) T _ (angularSlope_smooth
        $ angularStock_smooth R parameterInterval_open) hy he hn ha $ by
          simp [sub_eq_neg_add, iteratedDeriv_const_add hn0])
        $ half_lt_self heps
    intro y hy η he
    have hs : SmOn (axialSlope T T (bigTime R + T) T _) lD := axialSlope_smooth
      $ angularStock_smooth R parameterInterval_open
    have hA := hs.continuousOn.comp_continuous (.prodMk_left _) fun _ ↦ lmem $ original_interval_interior he
    have := fj _ _ id hs (Icc_subset_Icc_right (by linarith) hy) he bot_le ha
    simp [StockReference.logAmplitude, comp_def] at hA this ⊢
    rw [integral_sub (hA.intervalIntegrable 0 y) $ step_smooth.intervalIntegrable 0 y,
      ← integral_add_adjacent_intervals (step_smooth.intervalIntegrable 0 $ y - T)
        $ step_smooth.intervalIntegrable _ y, integral_congr (b := y - T)
        fun t ht ↦ ?_, integral_zero, zero_add]
    exact lt_of_le_of_lt (le_trans (abs_sub _ _) $ add_le_add this.le
        $ integral_norm_bound (M := 1) (by linarith) $ by grind [step_mem])
        $ by linarith
    grind
  choose pe pe' using physical_eq_log h0 hb h0 h0
  and_intros
  exact hL
  all_goals
    rintro X ⟨hX1, hX2⟩ η he
    have h := radius0_pos R
    have h0 := lt_of_lt_of_le h hX1
    have h1 := log_nonneg $ (one_le_div h).2 hX1
    have h2 := log_le_log (div_pos h0 h) $ div_le_div_of_nonneg_right hX2 h.le
    have hN := parameterInterval_open.mem_nhds $ original_interval_interior he
  intro n hn
  constructor
  exact (eventuallyEq_of_mem hN fun ξ hx ↦
      congrArg (· - _) (pe' hx h0)).iteratedDeriv_eq n ▸ hL.axial_jets _ ⟨h1, h2⟩ η he n hn
  intro hn0
  rw [(eventuallyEq_of_mem hN fun ξ hx ↦
    congrArg (log · - _) (pe hx h0)).iteratedDeriv_eq n]
  simpa using hL.positive_log_jets (logTime R X) ⟨h1, h2⟩ η he n hn hn0
  rw [pe (original_interval_interior he) h0, log_exp]
  exact hL.log_value _ ⟨h1, (logTime_le_iff _ h0).2 hX2⟩ η he
variable (hsmall)
theorem initialLog_natural η :
    initialLog (ofNatural F hLam hsmall hdelta hdeltaT hP0) η =
      log (F.f (InputOfNatural hLam F, η)) :=
  congrArg log $ ite_eq_left le_rfl
theorem initialU_natural η :
    initialU (ofNatural F hLam hsmall hdelta hdeltaT hP0) η =
      F.U (InputOfNatural hLam F, η) :=
  ite_eq_left le_rfl
theorem endpoint_rescale η :
    rescalePoint Λ (InputOfNatural hLam F, η) = (4, η) :=
  Prod.ext (scale_endpoint $ InputOfNatural hLam F) rfl
theorem initialU_error_jet_bound {E : CoefficientProfile d Λ C} n
    (heta : η ∈ parameterInterval) :
    |iteratedDeriv n (fun ξ ↦ initialU (ofNatural E.family hLam hsmall hdelta hdeltaT hP0) ξ -
      U j ξ) η| ≤ jetConstant d.coefficients 0 n / Λ :=
  by
  simp [initialU_natural, E.U_eq, endpoint_rescale, abs_of_pos hLam, div_eq_inv_mul, by simpa using iteratedDeriv_eta d.epsilon_pos E.coefficients.2 0 0 n (Y := 4) (by norm_num) heta]
  gcongr
  exact (coefficient_jet_bound E.norm_ball 0 n
    $ by norm_num).2
end
variable {h j σ Λ} {P0} (d : AnalyticInputs h j σ P0)
theorem naturalU_error_jet (E : CoefficientProfile d Λ C)
    (hY : Λ * X ∈ Ioo (-20) 20) (heta : η ∈ parameterInterval) n :
    iteratedDeriv n (fun ξ ↦ E.family.U (X, ξ) - U j ξ) η =
      1 / Λ * mixedSeries E.coefficients.2 0 n (Λ * X, η) :=
  by
  have := iteratedDeriv_eta d.epsilon_pos E.coefficients.2 0 0 n hY heta
  simp_all [E.U_eq, rescalePoint]
theorem spec_cs {g : Rfn} (hJ : IsOpen J) (hKJ : Icc a b ⊆ J) (hg : SmOn g J) N :
    ∃ B, 0 ≤ B ∧ ∀ η ∈ Icc a b, ∀ n ≤ N, |iteratedDeriv n g η| ≤ B :=
  (compact_jet_bound hJ hg isCompact_Icc hKJ N).imp fun _ ↦ .imp (le_trans zero_le_one) $ by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
theorem comp_jet {x B D n} {f g : Rfn} (hf : SmAt f x) (hg : SmAt g $ f x)
    (hB : ∀ i ≤ n, |iteratedDeriv i g (f x)| ≤ B) (h1 : 1 ≤ D)
    (hD : ∀ i, 1 ≤ i → i ≤ n → |iteratedDeriv i f x| ≤ D) :
    |iteratedDeriv n (g $ f ·) x| ≤ n.factorial * B * D ^ n := by
  simp [← norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv] at *
  exact comp_prefix_bound_at hf hg (le_trans (norm_nonneg _) $ hB 0 bot_le) h1 hB hD le_rfl
theorem ordered_seed_bounds hLam hsmall
    (hsigma : 0 < σ) (hscale : stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ)
    hP0 N :
    ∃ B ≥ 0, ∃ K ≥ 1, ∃ BJ ≥ 1,
      ∀ {C}, 0 < C → ∀ E : CoefficientProfile d Λ C,
      ∀ {δ hdelta} {hdeltaT : 2 * δ < rampLimit},
      let R := ofNatural E.family hLam hsmall hdelta hdeltaT hP0
      ∀ {T κ w1x w2x},
      δ ≤ bigTime R → 0 < w1x → 0 < w2x →
      SmallLogControl R uIcc1 N 1 T κ w1x w2x →
      (∀ X, 0 ≤ X → ∀ η ∈ uIcc1, ∀ n ≤ N,
        |iteratedDeriv n (fun ξ ↦ physicalF R T κ w1x w2x (X, ξ)) η| ≤ K / C ∧
        |iteratedDeriv n (fun ξ ↦ physicalU R T κ w1x (X, ξ)) η| ≤ B) ∧
      (∀ η ∈ uIcc1, ∀ n ≤ N,
        |iteratedDeriv n (endpointLog R T κ w1x w2x C) η| ≤ BJ) :=
  by
  have hph := (show SmOn (realPhase h j σ) parameterInterval from fun η hx ↦ by
    simpa using
      (d.phase_analytic η $ d.real_mem_compact $ Ioo_subset_Icc_self hx).contDiffAt.real_of_complex.contDiffWithinAt).const_smul Λ
  choose A _ ha using spec_cs parameterInterval_open original_interval_interior hph N
  choose D hD hj using finite_majorant (jetConstant d.coefficients 0) N
  choose B _ hB using spec_cs isOpen_compl_singleton (a := 1 / 8)
    (by simp) contDiffOn_log N
  choose L hL hl using finite_majorant _ N
  choose B0 hB0 hb0 using spec_cs parameterInterval_open original_interval_interior (uStar_smooth j).contDiffOn N
  choose K hK hk using finite_majorant _ N
  use B0 + D / Λ + 1, by positivity, K, hK,
    L + (1 + log (11 / 10) + |log 220|), le_add_of_le_of_nonneg hL $ by positivity
  intro C hC E δ hd hdT R T κ w1 w2 hb hw1 hw2 hc
  have : Λ * radius0 R = 4 := scale_endpoint $ InputOfNatural hLam _
  have hN {η} (he : η ∈ uIcc1) := parameterInterval_open.mem_nhds $ original_interval_interior he
  have hnat X : Λ * X ∈ Icc 0 (41 / 10) →
      ∃ g, SmOn g parameterInterval ∧
      (∀ ξ ∈ parameterInterval, E.family.f (X, ξ) = exp (g ξ) / C) ∧
      ∀ n ≤ N, ∀ η ∈ uIcc1, |iteratedDeriv n g η| ≤ L ∧
        |iteratedDeriv n (fun ξ ↦ E.family.U (X, ξ)) η| ≤ B0 + D / Λ := by
    rintro ⟨h0, h1⟩
    have hY20 : Λ * X ∈ Ioo (-20) 20 := by grind
    have hf : SmOn _ parameterInterval := (profile_smooth d.epsilon_pos
      E.coefficients.1).comp (contDiff_prodMk_right _).contDiffOn fun _ ↦ mk_mem_prod hY20
    have hp {ξ} (hx : ξ ∈ parameterInterval) := coefficient_phi_lower
       hsigma (profileErrorConstant_nonneg d) hscale _ E.norm_error h0 h1 hx
    have hs := hph.add $ hf.log $ by grind
    exists _, hs
    constructor
    intro ξ hx
    simp [E.f_eq, rescalePoint, exp_add, exp_log $ lt_trans (by norm_num) $ hp hx]
    ring
    intro n hn η he
    have hI := original_interval_interior he
    have hNe := hN he
    have hc i := coefficient_jet_bound E.norm_ball 0 i
      (p := (Λ * X, η)) $ by grind
    have hj1 i (hi : i ≤ N) : |iteratedDeriv i (fun ξ ↦ profile E.coefficients.1 (Λ * X, ξ)) η| ≤ D := by
      have := iteratedDeriv_eta d.epsilon_pos E.coefficients.1 0 0 i hY20 hI
      simp at this
      grind
    use le_trans (jet_transfer (hs.contDiffAt hNe) (hph.contDiffAt hNe)
      (by simpa using comp_jet (hf.contDiffAt hNe) (contDiffAt_log.2 $ by grind [hp hI])
                (fun i hi ↦ hB _ ⟨le_of_lt $ hp hI, le_of_abs_le $ hj1 0 bot_le⟩ i $ le_trans hi hn) hD
                fun i _ hin ↦ hj1 i $ le_trans hin hn)
      $ ha η he n hn) $ hl n hn,
      jet_transfer ((E.family.natural.U_smooth.comp
      (contDiff_prodMk_right _).contDiffOn fun _ ↦ mk_mem_prod hY20).contDiffAt
      hNe) (uStar_smooth j).contDiffAt ?_ $ hb0 η he n hn
    simp [naturalU_error_jet d E hY20 hI n, abs_of_pos hLam, div_eq_inv_mul]
    gcongr
    grind
  have : finalTime R - bigTime R = log (11 / 10) := by
    rw [finalTime, bigTime, ← log_div]
    all_goals grind
  choose _ _ hid hjet hju using hnat R.radius0 $ by grind
  have hiL n hn η he : |iteratedDeriv n (log C + initialLog R ·) η| ≤ L :=
    le_of_eq_of_le (congrArg abs $ (eventuallyEq_of_mem (hN he) fun ξ hq ↦ by
      erw [initialLog_natural, hid ξ hq, log_div, log_exp]
      ring
      all_goals positivity).iteratedDeriv_eq n) $ hjet n hn η he
  rcases hc with ⟨hF, haj, hpl, hlv⟩
  have hS := logAmplitude_smooth R parameterInterval_open T κ w1 w2
  have hV y (hy : 0 ≤ y) {η} (he : η ∈ uIcc1) n (hn : n ≤ N) :
      |iteratedDeriv n (fun ξ ↦ axialVelocity R T κ w1 (y, ξ)) η| ≤ B0 + D / Λ + 1 ∧
      (0 < n → |iteratedDeriv n (fun ξ ↦ logAmplitude R T κ w1 w2 (y, ξ)) η| ≤ L + 1) := by
    have hI := hN he
    rcases le_total R.finalTime y with h | h
    unfold axialVelocity
    rw [(eventuallyEq_of_mem hI fun ξ hq ↦ axialField_hold
      hw1 _ (axialStock_smooth R parameterInterval_open)
      (by linarith) h hq).iteratedDeriv_eq n, (eventuallyEq_of_mem hI fun ξ hq ↦
      logAmplitude_hold R T κ parameterInterval_open hw2 hF.le h hq).iteratedDeriv_eq n]
    all_goals use jet_transfer ((slice_smooth $ axialVelocity_smooth R parameterInterval_open).contDiffAt hI)
                ((initialU_smooth R).contDiffAt hI)
                (haj _ (by grind) η he n hn).le
                $ funext (initialU_natural hsmall) ▸ hju n hn η he, fun hn0 ↦ ?_
    rw [iteratedDeriv_const_add hn0]
    all_goals exact jet_transfer ((slice_smooth hS).contDiffAt hI)
                ((initialLog_smooth R).contDiffAt hI)
                (hpl _ (by grind) η he n hn hn0).le
                $ by simpa [iteratedDeriv_const_add hn0] using hiL n hn η he
  choose hV hW using hV
  have hl0 := hiL 0
  simp at hl0
  constructor
  intro X hX η he n hn
  dsimp [physicalF, physicalU]
  split_ifs with hx
  choose _ hs hid hl hu using hnat X ⟨by positivity, by nlinarith⟩
  simp [R, ofNatural, InputOfNatural] at hx ⊢
  simp [hx]
  constructor
  simp [(eventuallyEq_of_mem (hN he) hid).iteratedDeriv_eq n, abs_of_pos hC, div_eq_inv_mul]
  gcongr
  exact le_trans (comp_jet (hs.contDiffAt $ hN he) contDiff_exp.contDiffAt (B := exp $ L + 1) (fun _ _ ↦ by
      simpa [iteratedDeriv_eq_iterate] using le_of_abs_le $ le_add_of_le_of_nonneg (hl 0 bot_le η he) zero_le_one) (by linarith)
    fun i _ hin ↦ le_add_of_le_of_nonneg (hl i (le_trans hin hn) η he) zero_le_one) $ hk n hn
  linarith [hu n hn η he]
  have hy : 0 ≤ logTime R X := log_nonneg $ (one_le_div R.radius0_pos).2 $ by linarith
  use (comp_jet ((slice_smooth hS).contDiffAt $ hN he) contDiff_exp.contDiffAt (B := exp $ L + 1 - log C) (fun _ _ ↦ by
      simp [iteratedDeriv_eq_iterate]
      rcases le_total (logTime R X) $ bigTime R + w1 + w2 with h | h
      grind
      grind [logAmplitude_hold R T κ parameterInterval_open hw2 le_rfl h $ original_interval_interior he])
    (by linarith) fun i hi hin ↦ hW _ hy he i (le_trans hin hn) hi).trans ?_, hV _ hy he n hn
  rw [exp_sub, exp_log hC]
  field_simp
  bound
  intro η he n hn
  unfold endpointLog
  rcases n.eq_zero_or_pos with rfl | hn0
  simp
  grind [logAmplitude_hold R T κ parameterInterval_open hw2 le_rfl hF.le $ original_interval_interior he]
  rw [iteratedDeriv_const_add hn0]
  grind [hW R.finalTime (by linarith) he n hn hn0]
end TransitionRamp
end

-- === NavierStokes.ActivationContinuation ===
namespace ActivationContinuation
open StressActivation renaming shearSize → StressActivationShearSize
open Continuous And ReferenceBounds TransitionRamp ActivationStocks ReferencePath StressActivation ActivationCone ProfileHistories
open NaturalAxisData hiding D
open NaturalEntrance hiding coneSize ns p1 p2
attribute [local instance] instASBBf
section
variable (p q a b : ℝ)
def shearSize := a * (1 + (b / a) ^ 2)
def projection := p + q * (b / a)
def transverse := q - p * (b / a)
end
structure Relaxed (a b p q : ℝ) : Prop where
  first_positive : 0 < a
  projection_positive : 2 < projection p q a b
  cone : shearSize a b < coneBound (projection p q a b) (transverse p q a b)
theorem zero_axial_relaxed (ha : 0 < a) (ha2 : a ≤ 2) (hp : 2 < p) :
    Relaxed a 0 p q :=
  ⟨ha, by simpa [projection], by simpa [projection, shearSize] using lt_of_le_of_lt ha2 $ coneBound_gt_two hp⟩
section
variable {D} (P : Profiles D) (p : Point)
def shearA := -2 * p.1 * radialPartial P.f p / P.f p
def shearB := -2 * p.1 * radialPartial P.U p / P.E p
def IsRelaxed h p :=
  Relaxed (shearA P p) (shearB P p) (p1 P h p) $ p2 P h p
theorem logSlope_eq_shear :
    logSlope P p = 1 - shearA P p / 2 := by
  unfold logSlope shearA
  ring
abbrev StockJet := Fin 12 → ℝ
def stockJet : StockJet :=
  ![P.f p, P.U p, P.M p, parameterPartial P.M p, P.I p, parameterPartial P.I p,
    P.J p, parameterPartial P.J p, P.S p, parameterPartial P.S p,
    P.pressure p, parameterPartial P.pressure p]
abbrev FieldJet := Fin 4 → ℝ
def fieldJet :=
  ![P p, P.U p, parameterPartial P p, parameterPartial P.U p]
variable (h : ℝ) (p : Point) (z : StockJet)
def stockOneMap :=
  stockOne h p.1 p.2 (z 0) (z 2) (z 3) (z 4) (z 5) (z 6) $ z 7
def stockTwoMap :=
  stockTwo h p.1 p.2 (z 0) (z 1) (z 2) (z 3) (z 8) (z 9) (z 10) $ z 11
theorem stockJet_coordinates {p}
    (hp : p ∈ D.carrier) (hX : 0 < p.1) (hf : P.f p ≠ 0) :
    (stockOneMap h p $ stockJet P p, stockTwoMap h p $ stockJet P p) =
      (profileStockOne P h p, profileStockTwo P h p) :=
  Prod.ext (profileStockOne_eq P h hp hX.ne' hf).symm (profileStockTwo_eq P h hp hX).symm
end
theorem weightedGap_pos {g : Rfn} : 0 < a → (∀ t ∈ Icc a X, DifferentiableAt ℝ g t ∧ 6 / 5 ≤ t * deriv g t + 3 / 5 * g t) →
    2 < g a → a ≤ X → 2 < g X := by
  intro ha hg h2 haX
  have hd {t} (ht : t ∈ Icc a X) := ((hasDerivAt_log $ ne_of_gt $ lt_of_lt_of_le ha ht.1).const_mul (3 / 5)).exp.mul ((hg t ht).1.hasDerivAt.sub_const 2)
  refine sub_pos.1 $ pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (exp_pos _) $ sub_pos.2 h2)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ X) (HasDerivAt.continuousOn fun _ ↦ hd)
    (fun t ht ↦ (hd $ interior_subset ht).hasDerivWithinAt) (fun t ht ↦ ?_)
    ⟨le_rfl, haX⟩ ⟨haX, le_rfl⟩ haX)) $ exp_nonneg _
  have := lt_of_lt_of_le ha (interior_subset ht).1
  field_simp
  nlinarith [exp_pos (3 * log t / 5), (hg t $ interior_subset ht).2]
open NaturalAxisCoefficients
theorem compact_vector_perturbation [MetricSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [ProperSpace E] [NormedAddCommGroup F]
    (G : K × E → F) : Continuous G →
    ∃ M, ∀ ε > 0, ∃ δ > 0, ∀ p e, ‖e‖ < δ → ‖G (p, 0)‖ ≤ M ∧ ‖G (p, e) - G (p, 0)‖ < ε := by
  intro hG
  choose M hM using isCompact_univ.exists_bound_of_continuousOn (hG.comp $ .prodMk_left 0).continuousOn
  use M
  intro ε hep
  choose δ hde hb using compact_small_perturbation (fun q ↦ ‖G q - G (q.1, 0)‖) (by fun_prop) hep
  use δ, hde
  intro p e he
  use hM p trivial
  simpa using hb p e he
def densityJet X (z : FieldJet) :=
  ![z 1, z 3, 2 * X * z 0, 2 * X * z 2,
    z 1 * (2 * X * z 0), z 3 * (2 * X * z 0) + z 1 * (2 * X * z 2),
    z 1 ^ 2 - X * z 0 ^ 2, 2 * z 1 * z 3 - 2 * X * z 0 * z 2,
    z 0 ^ 2, 2 * z 0 * z 2]
theorem densityJet_value :
    densityJet p.1 (fieldJet P p) (HistoryRow.rec 0 2 4 6 8 r) = profileDensity P r p := by
  cases r
  all_goals rfl
section
variable {P : Profiles D} (hp : p ∈ D.carrier)
include hp
theorem densityJet_derivative :
    densityJet p.1 (fieldJet P p) (HistoryRow.rec 1 3 5 7 9 r) = parameterPartial (profileDensity P r) p := by
  cases r
  rfl
  exact .symm $ P.parameterPartial_H hp
  change _ = parameterPartial P.transportDensity p
  rw [P.parameterPartial_transportDensity hp, P.parameterPartial_H hp]
  rfl
  exact .symm $ P.parameterPartial_energyDensity hp
  exact .symm $ parameterPartial_square P hp
theorem profileHistory_parameter_formula :
    parameterPartial (profileHistory P r) p = deriv (profileInitial P r) p.2 +
      primitive (parameterPartial $ profileDensity P r) p := by
  cases r
  rotate_right
  exact (P.parameterPartial_pressure hp).trans $ congrArg _ $ parameterPartial_primitive (P.f_smooth.pow 2) hp
  all_goals
    simp [profileInitial]
    rw [← parameterPartial_primitive (profileDensity_smooth P _) hp]
    rfl
end
def endpointLogJet (N : Input) η :=
  let q := (N.endpoint, η)
  (log $ N.f q, parameterPartial N.f q / N.f q)
theorem abs_sub_of_common_center :
    |x - z| < (a : ℝ) → |y - z| < b → |x - y| < a + b := by grind
variable {h j σ Λ C} {P0 : Rfn} {d : AnalyticInputs h j σ P0} (F : ProfileFamily d Λ C)
    (hLam : 0 < Λ) (hsmall : SmallParameters h j)
    (hP0 : Sm P0)
structure RampParameters where
  (refTime actTime kappa widthU widthA : ℝ)
  refTime_pos : 0 < refTime
  refTime_bound : 2 * refTime < rampLimit
  actTime_pos : 0 < actTime
  actTime_le : actTime ≤ refTime
  kappa_pos : 0 < kappa
  kappa_lt_one : kappa < 1
  widthU_pos : 0 < widthU
  widthA_pos : 0 < widthA
  before_big : refTime ≤
    (ofNatural F hLam hsmall refTime_pos refTime_bound hP0).bigTime
  finish_before :
    (ofNatural F hLam hsmall refTime_pos refTime_bound hP0).bigTime + widthU + widthA <
      (ofNatural F hLam hsmall refTime_pos refTime_bound hP0).finalTime
variable {F hLam hsmall hP0} (r : RampParameters F hLam hsmall hP0)
namespace RampParameters
def reference :=
  ofNatural F hLam hsmall r.refTime_pos r.refTime_bound hP0
def profiles :=
  physicalProfiles
    (κ := kappa r) r.actTime_pos r.before_big r.widthU_pos r.widthA_pos
def startRadius := radius r.reference.radius0 r.actTime
def holdTime := r.reference.bigTime + widthU r + widthA r
def holdRadius := radius r.reference.radius0 r.holdTime
theorem hold_lt_final : holdRadius r ≤ 110 :=
  le_of_lt $ (lt_div_iff₀' r.reference.radius0_pos).1 $ (lt_log_iff_exp_lt $ div_pos (by norm_num) r.reference.radius0_pos).1
    r.finish_before
theorem start_le_hold : startRadius r ≤ holdRadius r := by
  have := r.reference.radius0_pos
  unfold startRadius holdRadius holdTime reference radius
  gcongr
  linarith [actTime_le r, before_big r, widthU_pos r, widthA_pos r]
open StockReference in
theorem physical_shears : p.2 ∈ uIcc1 → startRadius r ≤ p.1 →
    let t := r.reference.logTime p.1
    let s := step (r.reference.bigTime + widthU r) r.widthA t
    shearA r.profiles p = (1 - s) * kappa r * p1 r.reference.profiles h p + 4 / 5 * s ∧
    shearB r.profiles p = kappa r * (1 - step r.reference.bigTime r.widthU t) * p2 r.reference.profiles h p *
        (r.reference.profiles p / r.profiles p) := by
  intro hya hx
  have hX := lt_of_lt_of_le (mul_pos r.reference.radius0_pos $ exp_pos _) hx
  have hp := original_interval_interior hya
  have pe := physical_eq_log (κ := kappa r) r.actTime_pos r.before_big r.widthU_pos r.widthA_pos hp
  have hm := reference_mem (.ofNatural hLam F) hX.le hya
  choose e1 e2 using eventually_and.1 $ eventually_of_mem (Ioi_mem_nhds hX) pe
  rw [shearA, shearB, (radialPartial_hasDerivAt r.profiles.f_smooth hm).unique $ ((integrate_hasDerivAt _ (angularSlope_smooth
      $ angularStock_smooth _ parameterInterval_open) hp).comp _ $ Input.logTime_hasDerivAt _ hX).exp.congr_of_eventuallyEq e1,
    (radialPartial_hasDerivAt r.profiles.U_smooth hm).unique $ ((integrate_hasDerivAt _ (axialSlope_smooth
      $ axialStock_smooth _ parameterInterval_open) hp).comp _ $ Input.logTime_hasDerivAt _ hX).congr_of_eventuallyEq e2]
  have ht : _ ≤ r.reference.logTime p.1 := (Input.le_logTime_iff _ hX).mpr hx
  dsimp [profiles, reference, physicalProfiles, Profiles.E, p2] at *
  set R := ofNatural F hLam hsmall r.refTime_pos r.refTime_bound hP0
  have hc : chart R (logPoint R p) = p := by simp [chart, radius, logPoint, logTime, exp_log $ div_pos hX R.radius0_pos, mul_div_cancel₀ _ R.radius0_pos.ne']
  have : 0 < R.profiles p := hc ▸ f_pos R _ _ hp
  rw [e1.self_of_nhds, show (Input.ofNatural hLam F).logTime p.1 = R.logTime p.1 from rfl]
  simp [logAmplitude, logField]
  rw [← logPoint]
  simp [angularSlope, axialSlope, baseSlope, angularStock, axialStock, hc, profileStockOne, p1, ns]
  simp [logPoint, damping, activation, OutgoingSchedule.sigma_one $ (one_le_div r.actTime_pos).2 ht]
  field_simp
  ring_nf
  trivial
end RampParameters
open FromReference in
def InitialActivationBound
    {d : AnalyticInputs h j σ P0} {F : ProfileFamily d Λ C}
    (r : RampParameters F hLam hsmall hP0) :=
  let N := Input.ofNatural hLam F
  let L := refLog N r.refTime
  let U := refAxial N r.refTime
  let I := initial N r.refTime_pos r.refTime_bound P0 hP0
  ∃ θ > 0, θ ≤ 1 ∧ ∀ y ∈ Ioc 0 r.actTime, ∀ η ∈ uIcc1,
    let P := activatedProjection h N.endpoint I L U r.actTime r.kappa (y, η)
    let J := activatedCross h N.endpoint I L U r.actTime r.kappa (y, η)
    let V := StressActivationShearSize r.actTime r.kappa N.endpoint L U (y, η)
    2 < P ∧ V < coneBound P J ∧
    (y ≤ θ * r.actTime → 2 < V)
open OutgoingSchedule FromReference in
theorem natural_initial_activation (F : EntranceProfile d Λ C) : 0 < δ → 2 * δ < rampLimit →
    ∃ T > 0, ∀ r : RampParameters F.profile.family hLam hsmall hP0, r.refTime = δ → r.actTime ≤ T → InitialActivationBound r := by
  intro hd2 hdlim
  let N := Input.ofNatural hLam F.profile.family
  choose τ α M ht2 htd ha3 hM hb using natural_reference_bounds hLam F hd2 hdlim
  have hL := refLog_smooth N hd2 hdlim
  have hU := refAxial_smooth N hd2 hdlim
  choose P Q hP hQ hfactor using exists_log_stock_factors h N.endpoint_pos hL hU
    (initial_smooth N hd2 hdlim P0 hP0) hsmall
  choose Mb hMb using ((isCompact_Icc.prod isCompact_Icc).prod $ isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    $ ((hP.continuousOn.abs.add hQ.continuousOn.abs).add (inverseRelativeError_smooth hL).continuousOn.abs).mono
      fun q hq ↦ ⟨trivial, trivial, original_interval_interior hq.2.2⟩
  set c := comparisonConstant $ max M Mb
  have hC0 : 0 ≤ c := by
    unfold c comparisonConstant
    positivity
  choose delta' hd'2 hdprop using continuousAt_iff.mp (sigma_contDiff.continuous.continuousAt (x := 0)) (1 / (32 * M)) $ by positivity
  use τ ⊓ 1 ⊓ (1 / (16 * M * (c + 1))), by positivity
  simp only [le_min_iff, and_imp]
  rintro ⟨_, T, κ, _, _, _, _, hT0, _, hk0, hk1⟩ rfl hTa hTb hTs
  use delta' / 2 ⊓ 1, by positivity, min_le_right _ _
  rintro y ⟨hy0, hy⟩ η heta Pv Jv vv
  have hy1 := le_of_lt hy0
  choose ha'2 hr1 hr2 hb1 hba hb2 using hb y ⟨hy1, le_trans hy hTa⟩ η heta
  have he : 0 < activation T κ y := mul_pos (sub_pos.2 hk1) $ div_pos (FlatCutoff.edge_pos 1 $ div_pos hy0 hT0) $ sigma_denom_pos _
  have he0 := le_of_lt he
  have he1 : activation T κ y ≤ 1 := mul_le_one₀ (by linarith) (sigma_nonneg _) $ sigma_le_one _
  have hetaJ := original_interval_interior heta
  have hyd := le_trans (le_trans hy hTa) htd
  choose hm1 hm2 using stocks_natural hLam F.profile.family hP0 hd2 hdlim hyd hetaJ hsmall
  choose hl1 hl2 using stocks_logView_of_pullback N hd2 hdlim P0 hP0 (N.histories hd2 hdlim P0 hP0) h y hetaJ (exp_pos _) rfl (fun _ ↦ ⟨rfl, rfl⟩) (refF_logPullback N hd2 hdlim) $ refU_logPullback N hd2 hdlim
  have hT0' := ne_of_gt hT0
  choose h1 h2 using hfactor T hT0' κ (y / T) η hetaJ
  have h3 := inverse_relative_scaled_factor hT0' κ hL (y / T) hetaJ
  simp only [scaledDistance, ← activation_scaled hT0', mul_div_cancel₀ y hT0'] at h1 h2 h3
  rw [← hl1, hm1.trans (referenceP1_natural N hd2 hdlim hyd hetaJ).symm] at h1
  rw [← hl2, hm2.trans $ referenceP2_natural N hd2 hdlim hyd hetaJ] at h2
  choose hP hv hJ using show |Pv - _| ≤ _ ∧ |vv - damping T κ y * _| ≤ _ ∧ |Jv| ≤ _ by
    unfold Pv Jv vv activatedProjection activatedCross activatedStockOne activatedStockTwo shearSlope StressActivationShearSize
    rw [actualP1_eq T κ hL y hetaJ, actualP2_eq T κ hU y hetaJ]
    simpa [mul_assoc] using cone_comparison_from_stock_bounds (lt_of_lt_of_le ha3 ha'2) (damping_pos T κ y ⟨hk0, le_of_lt hk1⟩) (by
      unfold damping
      linarith) (by positivity) (le_trans (mul_le_of_le_one_right hy1 he1) $ le_trans hy hTb) (le_max_of_le_left hb1) (le_max_of_le_left hba) (le_max_of_le_left hb2) h1 h2 h3 $ le_trans (le_abs_self _) $ le_max_of_le_right $ hMb _ ⟨⟨⟨le_of_lt hk0, le_of_lt hk1⟩, le_of_lt hT0, hTb⟩, ⟨by positivity, (div_le_one hT0).2 hy⟩, heta⟩
  have hy' := (le_div_iff₀ $ by positivity).1 $ le_trans hy hTs
  have hs0 := mul_nonneg hC0 hy1
  have hs2 : M * (c * y) ≤ 1 / 16 := by nlinarith only [hy', hs0, hM, hy1]
  have hs1 := le_trans (le_mul_of_one_le_left hs0 hM) hs2
  simp only [abs_le, damping] at hP hv hJ
  have := mul_le_mul_of_nonneg_right hs1 he0
  have := mul_le_mul_of_nonneg_left hr1.le he0
  have hgap : activation T κ y ≤ Pv - vv := by linarith
  and_intros
  linarith
  by_cases hv2 : 2 < vv
  exact ((true_cone_iff hv2).2 ⟨by linarith, by nlinarith only [mul_le_mul (by linarith : vv - 2 ≤ M) (sq_le_sq' hJ.1 hJ.2) (sq_nonneg _) $ le_trans zero_le_one hM, mul_le_mul hs2 hs1 hs0 $ by norm_num, pow_le_pow_left₀ he0 hgap 2, pow_pos he 2]⟩).2
  exact lt_of_le_of_lt (le_of_not_gt hv2) $ coneBound_gt_two $ by linarith
  intro hth
  have hm : activation T κ y < 1 / (32 * M) := lt_of_le_of_lt (mul_le_of_le_one_left (sigma_nonneg _) $ by linarith) $ by
    simpa [sigma_zero le_rfl, abs_of_nonneg $ sigma_nonneg _] using hdprop $ by
      rw [dist_0_eq_abs, abs_of_nonneg $ div_nonneg hy1 hT0.le]
      linarith [le_trans ((div_le_iff₀ hT0).2 hth) $ min_le_left _ _]
  linarith [mul_le_mul_of_nonneg_left hr2 he0, (lt_div_iff₀ $ by positivity).1 hm]
structure ContinuationWitness (E : EntranceProfile d Λ C)
    (hLam : 0 < Λ) (hsmall : SmallParameters h j)
    (hP0 : Sm P0) N ε where
  parameters : RampParameters E.profile.family hLam hsmall hP0
  initial_activation : InitialActivationBound parameters
  relaxed : ∀ p, p.2 ∈ uIcc1 →
    p.1 ∈ Icc parameters.startRadius 110 → IsRelaxed parameters.profiles h p
  final_first : ∀ X ∈ Icc parameters.holdRadius 110, ∀ η ∈ uIcc1,
    2 < p1 parameters.profiles h (X, η)
  logarithmic_control : parameters.reference.SmallLogControl uIcc1 N ε
    parameters.actTime parameters.kappa parameters.widthU parameters.widthA
theorem relaxed_of_bounds : 0 < X0 → ∃ er > 0, ∃ D > 0, ∀ {κ A B p q R b y}, 0 < κ → κ < D → X0 ≤ A → ‖![A, B, 1]‖ ≤ M0 →
    ‖![p - A, q - B, R - 1]‖ < er → 9 / 4 < A ∨ 6 / 5 < |B| → (b ≤ y → 3 ≤ A) →
    Relaxed ((1 - step (b + κ) κ y) * κ * A + 4 / 5 * step (b + κ) κ y) (κ * (1 - step b κ y) * B * R) p q := by
  intro hX0
  set c := M0 / X0
  choose er her h5 using exists_pos_mul_lt one_pos $ 8 * (1 + 2 * c + M0 * c)
  choose D hD h6 using exists_pos_mul_lt one_pos $ 2 * M0 + 8 * M0 * c ^ 2
  use er, her, D, hD
  simp [pi_norm_le_iff_of_nonempty, pi_norm_lt_iff her, Fin.forall_fin_succ]
  intro κ A B p q R b y hk hkD hXA hAM hB hM hp hq hR hc hbig
  have hA := lt_of_lt_of_le hX0 hXA
  choose hs0 hs1 using step_mem b κ y
  have := mul_le_mul hkD.le (le_of_abs_le hAM) hA.le hD.le
  have := abs_lt.1 hp
  have : er ≤ 1 := by linarith [(by positivity : 0 ≤ (2 * c + M0 * c) * er)]
  by_cases hy : y ≤ b + κ
  simp [step_zero hk hy]
  set θ := 1 - step b κ y
  have : |θ| ≤ 1 := by grind
  have : |R| ≤ 2 := by grind
  have := abs_div B A ▸ div_le_div₀ (by positivity) hB hX0 $ le_trans hXA $ le_abs_self A
  have hd : κ * θ * B * R / (κ * A) = θ * (B / A) * R := by
    field_simp
  refine have hP := ?_
    ⟨by positivity, hP, lt_of_le_of_lt ?_ $ coneBound_gt_two hP⟩
  rw [projection, hd]
  have : |θ * (B / A) * ((q - B) * R + B * (R - 1))| ≤ 1 * c * (er * 2 + M0 * er) := by
    simp only [abs_mul]
    gcongr
    grw [abs_add_le, abs_mul, abs_mul]
    gcongr
  have : 9 / 4 < A + θ * B * (B / A) := by
    by_cases hyb : y ≤ b
    simp [θ, step_zero hk hyb]
    field_simp
    rcases hc with hc | hc
    nlinarith [mul_self_nonneg B]
    nlinarith only [sq_nonneg $ A - |B|, sq_abs B, mul_pos hA $ sub_pos.2 hc, hA]
    linarith [hbig $ le_of_not_ge hyb, mul_nonneg (sub_nonneg.2 hs1) $ mul_div_assoc B B A ▸ div_nonneg (mul_self_nonneg B) hA.le]
  grind
  rw [shearSize, hd, ← sq_abs]
  have : κ * A * (1 + |θ * (B / A) * R| ^ 2) ≤ D * M0 * (1 + (1 * c * 2) ^ 2) := by
    gcongr
    simp only [abs_mul]
    gcongr
  linarith
  simp [step_one hk $ le_of_not_ge hy]
  choose t0 t1 using step_mem (b + κ) κ y
  apply zero_axial_relaxed
  all_goals nlinarith [hbig $ by linarith, (by positivity : 0 ≤ M0 * c ^ 2 * D)]
theorem ball5 : |a| ≤ x → |b| ≤ x → |c| ≤ x ∧ |m| ≤ x → |n| ≤ x → ![a, b, c, m, n] ∈ closedBall 0 x := by
  simp_all [pi_norm_le_iff_of_nonempty, Fin.forall_fin_succ]
open RampParameters in
theorem exists_activation_continuation
    (d : AnalyticInputs h j σ P0) (hsmall : SmallParameters h j)
    (hsigma : 0 < σ) (hP0 : Sm P0) (hnu : 0 < ν)
    (hcut : ∀ η ∈ Icc (-1) 1, |Z h j P0 η| ≤ ν →
      99 / 100 < chi h j σ η) :
    ∃ M, ∀ Λ, ∀ hLam : 0 < Λ, M ≤ Λ →
      ∃ C0, ∀ C, C0 ≤ C →
        ∃ E : EntranceProfile d Λ C,
          ∀ N ε, 0 < ε → Nonempty (ContinuationWitness E hLam hsmall hP0 N ε) := by
  choose G hgrad using isCompact_Icc.exists_bound_of_continuousOn (realGradient_continuous h j hsigma).continuousOn
  have hG := le_trans (norm_nonneg _) $ hgrad 0 ⟨le_of_lt neg_one_lt_zero, zero_le_one⟩
  let cv := d.coefficients
  have hj0 := jetConstant_nonneg cv
  let J := jetConstant cv
  choose B hB1 hB2 hB3 hB4 hB5 using (⟨2 + J 0 0 + 9 * J 0 1 + 5 * J 1 0, by grind⟩ : ∃ B, 1 < B ∧ 2 + J 0 0 ≤ B ∧ 2 + J 0 1 ≤ B ∧ 5 * J 1 0 ≤ B ∧ 1 + 8 * J 0 1 ≤ B)
  have hd0 := hP0.continuous_deriv $ by simp
  have hjb := jetBound_nonneg cv.epsilon_pos 1 0
  have hre := mul_nonneg hjb $ profileErrorConstant_nonneg d
  choose Mq hqmodel using qModel_uniform_lower cv hsmall hsigma B hre
  choose Me hentrance using exists_entranceProfile d hsmall hsigma hP0 hnu hcut
  choose τ htauq hnmodel using compact_small_perturbation (uncurry $ nModel h j P0 (B := B)) (by
    change ℝ → ℝ at P0
    have := hP0.continuous
    unfold uncurry nModel W U NaturalAxisData.d
    fun_prop) $ half_pos hnu
  have hmc := (qRemainder_continuous h j hsigma).comp
      (f := fun p : (uIcc1 × BoundedJets (2 + B)) × ℝ ↦ ((((1, ↑p.1.1), 1), Matrix.vecCons 1 $ Fin.tail p.1.2.1), (p.2, -2 / 5))) $ by fun_prop
  have := chi_continuous h j hsigma
  choose M0 hM0 habs using compact_absorption
    (fun p ↦ L h p.1 * chi h j σ p.1)
    _ (by
      unfold L
      fun_prop) (hmc.comp₂ continuous_id $ continuous_const (y := 0))
    (fun p ↦ mul_nonneg (L_pos hsmall p.1.2).le (chi_bounds h j hsigma _).1) (7 / 4)
    fun p hz ↦ by
      simp [ne_of_gt $ L_pos hsmall p.1.2] at hz
      norm_num [qRemainder, U,
        chi_zero_imp_H_zero h j hsigma hz, gradient_zero_of_chi_zero h j hsigma hz]
      nlinarith only [neg_W_lower_bound hsmall p.1.2, mul_nonneg hsmall.h_pos.le $ sq_nonneg ↑p.1,
        mul_pos hsmall.h_pos hsmall.j_pos, p.1.2.1, hsmall.h_pos, hsmall.h_le, hsmall.j_le]
  choose tq htq hpert using compact_small_perturbation _ hmc one_half_pos
  use 1 ⊔ AxisReference.stabilityScale cv.epsilon (profileErrorConstant d) ⊔ M0 ⊔ (1 + 1 / tq) ⊔ Mq ⊔ Me ⊔ (1 + 1 / τ)
  simp only [max_le_iff, and_imp]
  intro Λ hL hM1 hscale hM0' htq' hMq hMe hMtau
  let K := 1 + amplitudeConstant d Λ G
  use entranceNormalization d Λ ν ⊔ (1 + 220 * K ^ 2 / τ) ⊔ (1 + 9 * K * Λ / ν)
  simp only [max_le_iff, and_imp]
  intro C hCe hCtau hCK
  have hC0 := lt_of_lt_of_le (by positivity) hCtau
  rcases hentrance Λ hMe C hCe with ⟨E⟩
  use E
  intro N ε hep
  let Ep := E.profile
  let Ef := Ep.family
  let Y := Input.ofNatural hL Ef
  have hX0 := div_pos four_pos hL
  have hn η (heta : η ∈ uIcc1) := Y.endpoint_f_pos $ original_interval_interior heta
  have hn' η heta := ne_of_gt $ hn η heta
  have hf1 := Y.f_smooth.continuousOn.comp' (continuousOn_const.prodMk $ continuousOn_id' _) fun _ ↦ endpoint_mem Y
  choose α hal hmin using isCompact_Icc.exists_forall_le' hf1 hn
  choose B1 hb1 using isCompact_Icc.exists_bound_of_continuousOn (f := endpointLogJet Y)
    $ (hf1.log hn').prodMk $ (((Y.f_smooth.continuousOn_fderiv_of_isOpen (domain_isOpen _)
      $ by simp).clm_apply continuousOn_const).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ ↦ endpoint_mem Y).div hf1 hn'
  choose B0 hb0 using isCompact_Icc.exists_bound_of_continuousOn
    (hP0.continuous.prodMk hd0).continuousOn
  let R1 := K / C + B + 6
  choose K0 hden using compact_vector_perturbation (fun q : (Icc 0 110 × closedBall (0 : FieldJet) R1) × FieldJet ↦
    densityJet q.1.1.val $ q.1.2.val + q.2) (by
    unfold densityJet
    fun_prop)
  let BS := max R1 $ B0 + K0 * 110
  choose M0 htr using compact_vector_perturbation (fun q : ((Icc (4 / Λ) 110 × uIcc1) × closedBall (0 : StockJet) BS) × StockJet ↦
    let p := q.1.1
    let z := q.1.2.1
    let w := z + q.2
    let f := α / 4 ⊔ w 0
    ![stockOne h p.1 p.2 f (w 2) (w 3) (w 4) (w 5) (w 6) $ w 7,
      stockTwo h p.1 p.2 f (w 1) (w 2) (w 3) (w 8) (w 9) (w 10) $ w 11,
      z 0 / f]) (by
    unfold stockOne stockTwo massFlux angularRemainder NaturalAxisData.d L
    repeat' apply matrixVecCons
    all_goals first | exact .div₀ ((continuous_apply 0).comp $ by fun_prop) (by fun_prop) fun q ↦ by positivity | fun_prop (disch :=
      intro q
      have := lt_of_lt_of_le hX0 q.1.1.1.2.1
      have := L_pos hsmall q.1.1.2.2
      positivity))
  choose er her D hD hrel using relaxed_of_bounds hX0
  choose τ htau htr using htr _ her
  let m := τ ⊓ α / 4
  have hta : 0 < m := lt_min htau $ div_pos hal four_pos
  choose ρ hrho hden using hden (m / 111) $ div_pos hta $ by norm_num
  choose e heP hem using exists_between $ show 0 < m / 2 ⊓ ρ / 2 ⊓ 1 / Λ ⊓ 1 / C by positivity
  simp only [lt_min_iff] at hem
  have hab {x y z b} : |x - y| < e + e → |Λ * (y - z)| ≤ b → |Λ * (x - z)| ≤ 2 + b := by
    simp only [abs_le, abs_lt]
    intro he hb
    constructor
    all_goals nlinarith only [he, hb, hL, (le_div_iff₀' hL).1 hem.1.2.le]
  choose tau1 htau1 ht using (compact_vector_perturbation
    (fun q : closedBall (0 : R2) B1 × R2 ↦ let w := q.1 + q.2
      (exp w.1, exp w.1 * w.2)) $ by fun_prop).choose_spec e heP
  choose δ hde hdT hEnd using exists_transition_control Y heP
  let Qr := Y.histories hde hdT P0 hP0
  have rm {p} (hp : p ∈ holdSet) := reference_mem Y hp.1.1 hp.2
  have hsl {p s} : p ∈ holdSet → s ∈ Icc 0 p.1 → (s, p.2) ∈ holdSet := fun hp h ↦ ⟨Icc_subset_Icc_right hp.1.2 h, hp.2⟩
  have hf {p} hp : 0 < Qr p := Y.refF_pos δ (rm hp) hp.1.1
  have hJ : ∀ p ∈ holdSet, |Λ * p.1 * radialPartial Qr.U p| ≤ B ∧ |Λ * (Qr.U p - U j p.2)| ≤ B ∧ |Λ * (parameterPartial Qr.U p - 4)| ≤ B ∧ |parameterPartial Qr p / Qr p - Λ * realGradient h j σ p.2| ≤ B ∧ |Qr p| ≤ K / C ∧ |parameterPartial Qr p| ≤ K / C := by
    rintro p ⟨⟨hp, -⟩, hy⟩
    have hend := initial_entrance hL (p := (_, _)) hX0.le le_rfl hy
    have hk {x y} : |x - y| < e → |y| ≤ amplitudeConstant d Λ G / C → |x| ≤ K / C := by
      intros
      rw [add_div]
      linarith [abs_sub_abs_le_abs_sub x y]
    simp only [Qr, Input.histories]
    constructor
    rcases hp.eq_or_lt with hz | hX
    simp [← hz]
    linarith only [hB1]
    rw [mul_assoc, (spec_slope Y hde hdT (original_interval_interior hy) hX).2, mul_left_comm, abs_mul]
    by_cases ht : Y.logTime p.1 < rampLimit
    rw [abs_of_nonneg slopeCutoff_mem.1, ← mul_assoc]
    exact le_trans (le_trans (mul_le_of_le_one_left (abs_nonneg _) slopeCutoff_mem.2) (natural_U_bounds Ep hL $ logtime_entrance Y hX hy ht).2.2) hB4
    simp [slopeCutoff_zero hde $ le_trans hdT.le $ le_of_not_gt ht]
    linarith
    rcases le_total p.1 Y.endpoint with hx | hx
    have hend := initial_entrance hL hp hx hy
    choose r1 r2 using eventually_and.1 $ eventually_of_mem (prod_mem_nhds (Iio_mem_nhds $ lt_of_le_of_lt hx $ lt_mul_of_one_lt_right Y.endpoint_pos $ one_lt_exp_iff.2 hde) $
      parameterInterval_open.mem_nhds $ original_interval_interior hy) fun q hq ↦ Y.ref_eq_natural hde hdT hq.2 hq.1.le
    unfold parameterPartial
    rw [EventuallyEq.fderiv_eq r1, EventuallyEq.fderiv_eq r2, r1.self_of_nhds, r2.self_of_nhds]
    have c1 {x} : |x - x| < e := by simpa
    choose c2 c3 c5 using intro @c1 $ intro @c1 @c1
    have c4 {x : ℝ} : |x - x| < 1 := by simp
    rotate_left
    choose c1 c2 c3 c4 c5 using hEnd p hx hy
    all_goals
      choose n1 n2 using natural_amplitude_bounds Ep hsigma hL hC0 hscale hG hend $ hgrad p.2 hy
      choose u1 u2 u3 using natural_U_bounds Ep hL hend
      use le_trans (hab (lt_add_of_lt_of_pos c2 heP) u1) hB2, le_trans (hab (lt_add_of_lt_of_pos c3 heP) u2) hB3, le_trans (le_trans (abs_sub_le ..) $ add_le_add c4.le $ natural_log_bound Ep hsigma hC0 hscale hend) hB5, hk c1 n1, hk c5 n2
  choose hJc hJa hJb hJd hJe hJf using hJ
  let sb (p : Point) := 47 / 50 * L h p.2 * Λ * chi h j σ p.2
  have hsourceq p : p ∈ holdSet →
      sb p + 12 / 5 < sourceQ Qr h p := by
    intro hp
    open NaturalAxisBridge in
    have hi := original_interval_interior hp.2
    have hh := normalized_history_bounds hJa hJb hp $ rm hp
    by_cases ht : 0 < p.1 ∧ Y.logTime p.1 < rampLimit
    choose hz _ using spec_slope Y hde hdT hi ht.1
    have hq : rescalePoint Λ p ∈ entranceSet := logtime_entrance Y ht.1 hp.2 ht.2
    have hphi := le_of_lt $ coefficient_phi_lower hsigma (profileErrorConstant_nonneg d) hscale _ Ep.norm_error hq.1.1 hq.1.2 hi
    rw [show Y.f = Ef.f from rfl, radialPartial_eq_partialY (F := Ef.f) $ Ef.natural.f_smooth.contDiffAt $ dmn $ entrance_mem_strip hq, Ep.f_eq, angularField, angularProfile_radial_log_derivative (div_pos (exp_pos _) hC0 :) ] at hz
    rw [sourceQ_model Qr h j σ hL.ne' hphi p (θ := slopeCutoff δ $ Y.logTime p.1) ?_]
    refine hqmodel Λ hMq (⟨_, hq⟩, ⟨_, slopeCutoff_mem⟩, ⟨_, ball5 (abs_le.2 ⟨by linarith, ?_⟩) (hJa p hp) hh $ hJd p hp⟩) (partialY (profile Ep.coefficients.1) (rescalePoint Λ p) - sourceJets cv.epsilon_pos (referencePair cv) (rescalePoint Λ p) 1) ?_
    exact le_trans (le_abs_self _) $ le_trans (mixedSeries_zero _ ▸ (coefficient_jet_bound Ep.norm_ball 0 0 $ entrance_abs_le_five hq).1) $ by linarith
    rw [partialY_profile cv.epsilon_pos _ $ entrance_mem_strip hq]
    exact le_trans (mixedSeries_sub_bound cv.epsilon_pos _ 1 0 $ entrance_abs_le_five hq) $ by
      rw [mul_div_assoc]
      gcongr
      exact le_trans ((norm_fst_le _).trans Ep.norm_error) $ div_le_div_of_nonneg_left (profileErrorConstant_nonneg d) hL $ by linarith
    simp [Qr, Input.histories, hz, rescalePoint, mul_div_assoc, mul_assoc]
    rw [sourceQ_model Qr h j σ hL.ne' ?_ p ?_]
    exact hqmodel Λ hMq (⟨(0, _), by norm_num, hp.2⟩, ⟨0, by norm_num⟩, ⟨_, ball5 (abs_one.trans_le hB1.le) (hJa p hp) hh $ hJd p hp⟩) 0 $ by
      simp
      positivity
    norm_num
    rcases hp.1.1.eq_or_lt with h0 | hXp
    simp [← h0]
    exact (spec_slope Y hde hdT hi hXp).1.trans $ by simp [slopeCutoff_zero hde $ le_trans hdT.le $ le_of_not_gt $ not_and.1 ht hXp]
  have hsourcen p : p ∈ holdSet →
      |Qr.axialSource h p - Z h j P0 p.2| < ν / 2 := by
    intro hp
    convert hnmodel (⟨_, hp.2⟩, ⟨_, ball5 (hJa p hp) (hJb p hp) (normalized_history_bounds hJa hJb hp $ rm hp) $ hJc p hp⟩) _ (pressureJets_small Qr (rm hp) hp.1 htauq hMtau hCtau
      (fun _ ↦ hJe _ ∘ hsl hp) fun _ ↦ hJf _ ∘ hsl hp) using 3
    simp [Qr, Input.histories, nModel, pressureJets]
    open StressAlgebra in unfold Profiles.axialSource axialSource Profiles.W W NaturalAxisData.d NaturalAxisData.D A axialExponent velocityExponent coordinateFactor
    field_simp
    ring
    simp [nModel, Z, H]
  have hb : δ ≤ (ofNatural Ef hL hsmall hde hdT hP0).bigTime := le_trans (by
    unfold rampLimit at hdT
    linarith) $ log_le_log (by norm_num) (by
    field_simp
    linarith : 41 / 40 ≤ 100 / (4 / Λ))
  choose Ts hTs hInitial using natural_initial_activation E hde hdT
  choose t0 ht0 hW using exists_joint_small_control N hep hb
  choose t1 ht1 hC1 using exists_joint_small_control 1 (lt_min heP htau1) hb
  choose T hT hTm using exists_between $ lt_min ht0 $ lt_min ht1 $ lt_min hTs $ lt_min hde $ lt_min hD one_pos
  simp at hTm
  choose a0 a1 a2 a3 a4 a5 using hTm
  choose hcon _ using hW T ⟨hT, a0⟩
  choose _ hu hv using hC1 T ⟨hT, a1⟩
  let r := RampParameters.mk δ T T T T hde hdT hT a3.le hT a5 hT hT hb hcon.1
  let P := r.profiles
  have rf {p} : p ∈ holdSet → ‖fieldJet Qr p‖ ≤ R1 := by
    intro hp
    have hx {x} (hx : |Λ * x| ≤ B) : -B ≤ x ∧ x ≤ B :=
      abs_le.1 $ le_trans (le_mul_of_one_le_left (abs_nonneg x) hM1) $ by rwa [abs_mul, abs_of_pos hL] at hx
    have := hx $ hJa p hp
    unfold U at this
    simp [R1, pi_norm_le_iff_of_nonempty, Fin.forall_fin_succ, fieldJet, abs_le]
    and_intros
    all_goals linarith only [this, hx $ hJb p hp, abs_le.1 $ hJe p hp, abs_le.1 $ hJf p hp, hp.2.1, hp.2.2, hsmall.j_pos, hsmall.j_le]
  simp only [initialU_natural, initialLog_natural, lt_min_iff] at hu hv
  choose hu hl using hu
  have hG {q} : q ∈ holdSet → |P.U q - Qr.U q| < e + e ∧
      |parameterPartial P.U q - parameterPartial Qr.U q| < e + e ∧
      |parameterPartial P q / P q - parameterPartial Qr q / Qr q| < e + 1 ∧
      (q.1 ≤ holdRadius r → ‖fieldJet P q - fieldJet Qr q‖ < e + e) := by
    intro hq
    choose hm hy using intro (rm hq) hq.2
    have hpos : 0 < P q := physicalF_positive hm hq.1.1
    by_cases hx : q.1 ≤ 4 / Λ
    have e0 : fieldJet P q = fieldJet Qr q := by
      simp [fieldJet]
      and_intros
      iterate 2 exact ite_eq_left hx
      all_goals refine (parameterPartial_hasDerivAt ?_ hm).unique $ (parameterPartial_hasDerivAt ?_ hm).congr_of_eventuallyEq $ .of_forall fun _ ↦ ite_eq_left hx
      all_goals first | apply Profiles.f_smooth | apply Profiles.U_smooth
    simp [fieldJet] at e0
    simp [fieldJet, e0, heP]
    positivity
    have hp := intro (le_of_not_ge hx) hq.1.2
    have hm' := Y.radialDomain.isOpen.mem_nhds hm
    have hme := dmn $ endpoint_mem Y hy
    have hNf := hn _ hy
    choose c1 c2 c3 c4 c5 using hEnd q hp.1 hy
    have hU := abs_sub_of_common_center (hu _ hp _ hy 0 zero_le_one).1 c2
    have hUy := abs_sub_of_common_center (first_parameter_difference (P.U_smooth.contDiffAt hm')
      (Y.U_smooth.contDiffAt hme) ▸ hu _ hp _ hy 1 le_rfl).1 c3
    choose hlp hlq using first_log_difference (P.f_smooth.contDiffAt hm') (Y.f_smooth.contDiffAt hme) hpos.ne' hNf.ne' ▸
      hl _ hp _ hy 1 le_rfl one_pos
    use hU, hUy, abs_sub_of_common_center hlp c4
    intro he
    have hf := (ht ⟨_, mem_closedBall_zero_iff.2 $ hb1 _ hy⟩ ((log $ P q, parameterPartial P q / P q) -
      endpointLogJet Y q.2) $ max_lt (hv _ ⟨hp.1, he⟩ _ hy).2 hlq).2
    simp [pi_norm_lt_iff $ add_pos heP heP, Fin.forall_fin_succ, endpointLogJet, exp_log hpos, exp_log hNf, mul_div_cancel₀ _ $ ne_of_gt hpos,
      mul_div_cancel₀ _ $ ne_of_gt hNf] at hf ⊢
    use abs_sub_of_common_center hf.1 c1, hU, abs_sub_of_common_center hf.2 c5, hUy
  choose hGa hGb hGc hGd using @hG
  have hbh (p : Point) : p.2 ∈ uIcc1 → startRadius r ≤ p.1 → p.1 ≤ holdRadius r →
      IsRelaxed r.profiles h p := by
    intro hya hs he
    have hX4 := le_trans (le_mul_of_one_le_right hX0.le $ one_le_exp hT.le) hs
    have hXp := lt_of_lt_of_le hX0 hX4
    have hXl := le_of_lt hXp
    have hX : p ∈ holdSet := ⟨intro hXl $ le_trans he r.hold_lt_final, hya⟩
    have hpQ := rm hX
    have hLp := L_pos hsmall hya
    have hra := reference_antitone E hL hde hdT hP0 hya
    have hPL {a q} : 0 ≤ a → a ≤ p.1 → 0 ≤ q → q ≤ sb p + 12 / 5 →
        2 * L h p.2 * a * Qr (a, p.2) * p1 Qr h (a, p.2) + q * Qr p * (p.1 ^ 2 - a ^ 2) ≤ 2 * L h p.2 * p.1 * Qr p * p1 Qr h p := by
      intro ha haX hq hsource
      rcases p with ⟨X, η⟩
      dsimp only at *
      have e {x} : x ∈ Icc 0 X → 2 * L h η * x * Qr (x, η) * p1 Qr h (x, η) = ∫ s in 0..x, Qr.angularSource h (s, η) := by
        intro hx
        rcases hx.1.eq_or_lt with rfl | hx0
        simp
        rw [p1_primitive Qr hx0.ne' h]
        unfold Profiles.H primitive
        field_simp [ne_of_gt $ hf $ hsl hX hx]
      have hi := radial_slice_intervalIntegrable (Qr.angularSource_smooth h) hpQ
      have h0 := radial_slice_intervalIntegrable (Qr.angularSource_smooth h) $ rm $ hsl hX ⟨ha, haX⟩
      replace hi := h0.symm.trans hi
      rw [e ⟨ha, haX⟩, e ⟨hXl, le_rfl⟩, ← integral_add_adjacent_intervals h0 hi]
      have := integral_mono_on haX ((continuous_const.mul continuous_id).intervalIntegrable a X) hi
        (f := fun s ↦ 2 * Qr (X, η) * q * s) fun s hs ↦ by
          have hs0 := Icc_subset_Icc_left ha hs
          have hq' := hsl hX hs0
          rw [angularSource_eq Qr (rm hq') $ ne_of_gt $ hf hq']
          unfold Profiles.H
          nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_left (hra hs0.1 hXl hs.2) $ mul_nonneg zero_le_two hs0.1) (hsource.trans (hsourceq _ hq').le) hq $ mul_nonneg (mul_nonneg zero_le_two hs0.1) (hf hq').le]
      rw [integral_const_mul, integral_id] at this
      linarith only [this]
    have hsb : 0 ≤ sb p := mul_nonneg (by positivity) (chi_bounds h j hsigma _).1
    have hf := hf hX
    have h3 := mul_pos (mul_pos hLp hXp) hf
    have hp1 : p.1 ≤ p1 Qr h p := by
      nlinarith only [hPL le_rfl hXl (by norm_num) $ le_add_of_nonneg_left hsb, L_le_one hsmall p.2, h3, mul_pos (mul_pos hXp hXp) hf]
    have hd {t} (ht : t ∈ Icc 0 p.1) {i} := by
      have hq := hsl hX ht
      have h := hden (⟨t, hq.1⟩, ⟨_, mem_closedBall_zero_iff.2 $ rf hq⟩) _ $ lt_trans (hGd hq $ le_trans ht.2 he) $ by linarith
      simp at h
      exact intro (le_trans (norm_le_pi_norm _ i) h.1) $ le_trans (norm_le_pi_norm _ i) h.2.le
    choose hb hb2 using max_le_iff.1 $ hb0 _ hya
    have hrow k : |profileHistory Qr k p| ≤ BS ∧ |parameterPartial (profileHistory Qr k) p| ≤ BS := by
      rw [profileHistory_eq_initial_add_primitive, profileHistory_parameter_formula hpQ]
      constructor
      all_goals refine le_trans (le_trans (abs_add_le _ _) $ add_le_add (by
        cases k
        all_goals simp [profileInitial, le_trans (norm_nonneg _) hb]
        assumption) $ integral_abs_le hX.1 fun t ht ↦ ?_) le_sup_right
      exact densityJet_value ▸ (hd ht).1
      exact densityJet_derivative (rm $ hsl hX ht) ▸ (hd ht).1
    have hrow' k : |profileHistory P k p - profileHistory Qr k p| < m ∧
        |parameterPartial (profileHistory P k) p - parameterPartial (profileHistory Qr k) p| < m := by
      simp [profileHistory_eq_initial_add_primitive, profileHistory_parameter_formula hpQ,
        (by
          cases k
          all_goals rfl : profileInitial P k = profileInitial Qr k), primitive]
      rw [← integral_sub, ← integral_sub]
      rotate_left
      iterate 2 exact radial_slice_intervalIntegrable (parameterPartial_smooth $ profileDensity_smooth _ _) hpQ
      iterate 2 exact radial_slice_intervalIntegrable (profileDensity_smooth _ _) hpQ
      constructor
      all_goals refine lt_of_le_of_lt (integral_abs_le hX.1 (K := m / 111) fun t ht ↦ ?_) $ by linarith only [hta]
      exact densityJet_value ▸ densityJet_value ▸ (hd ht).2
      have := rm $ hsl hX ht
      exact densityJet_derivative this ▸ densityJet_derivative this ▸ (hd ht).2
    choose hq1 hq2 using show stockJet Qr p ∈ closedBall 0 BS ∧ ‖stockJet P p - stockJet Qr p‖ < m by
      have hf : _ ≤ BS := le_trans (rf hX) le_sup_left
      have hf' : _ < m := lt_trans (hGd hX he) $ by linarith
      simp [pi_norm_le_iff_of_nonempty, pi_norm_lt_iff hta, Fin.forall_fin_succ, fieldJet, stockJet, ← profileHistory.eq_1, ← profileHistory.eq_2, ← profileHistory.eq_3, ← profileHistory.eq_4, ← profileHistory.eq_5] at hf hf' ⊢
      simp [hf, hf', hrow, hrow']
    have hqfl : α / 2 < stockJet Qr p 0 := by
      show _ < Y.refF δ p
      linarith [abs_lt.1 (hEnd p hX4 hya).1, hmin _ hya, min_le_right τ $ α / 4]
    have hq0 := ne_of_gt $ lt_trans (half_pos hal) hqfl
    have hS P hf : stockOneMap h p (stockJet P p) = p1 P h p ∧
        stockTwoMap h p (stockJet P p) = p2 P h p :=
      (Prod.ext_iff.1 $ stockJet_coordinates P h hpQ hXp hf).imp_right (·.trans $ by
        unfold profileStockTwo p2 ns
        ring)
    simp [stockOneMap, stockTwoMap] at hS
    have hx := htr ((⟨_, hX4, hX.1.2⟩, ⟨_, hya⟩), ⟨_, hq1⟩) _ $ lt_of_lt_of_le hq2 inf_le_left
    simp [max_eq_right (by linarith [abs_sub_lt_iff.1 $ (pi_norm_lt_iff hta).1 hq2 0, min_le_right τ $ α / 4] : α / 4 ≤ stockJet P p 0), max_eq_right (by linarith : α / 4 ≤ stockJet Qr p 0),
      hq0, hS P $ ne_of_gt $ physicalF_positive hpQ hXl,
      hS Qr hq0] at hx
    simp [IsRelaxed, physical_shears r hya hs]
    refine hrel hT a4 (le_trans hX4 hp1) hx.1 hx.2 ?_ ?_
    show _ < p1 Qr h p ∨ _ < |p2 Qr h p|
    by_cases hchi : 99 / 100 ≤ chi h j σ p.2
    have h23 : 23 / 10 ≤ p1 Qr h (4 / Λ, p.2) := by
      choose this _ using stocks_natural hL Ef hP0 hde hdT hde.le hpQ.2 hsmall
      simp [radius, Input.fromLog] at this
      exact (Ef.slope p.2 hpQ.2 hchi).le.trans_eq this.symm
    have hfa := hra hX0.le hXl hX4
    have : sb p * (4 / Λ) = 94 / 25 * L h p.2 * chi h j σ p.2 := by
      field_simp [sb]
      ring
    left
    nlinarith only [hPL hX0.le hX4 hsb $ le_add_of_nonneg_right $ by norm_num, mul_le_mul_of_nonneg_left (mul_le_mul hfa h23 (by norm_num) $ le_trans hf.le hfa) (by positivity : 0 ≤ 2 * L h p.2 * (4 / Λ)),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hX4) hf.le) (by linarith only [this, hLp, mul_le_mul_of_nonneg_left hchi hLp.le, mul_le_mul_of_nonneg_left hX4 hsb] :
        0 ≤ sb p * (p.1 + 4 / Λ) - 23 / 5 * L h p.2), h3]
    have hI := integral_norm_bound hXl fun s hs ↦ le_of_lt $ hsourcen _ $ hsl hX $ Ioc_subset_Icc_self hs
    simp [integral_sub (radial_slice_intervalIntegrable (Qr.axialSource_smooth h) hpQ) intervalIntegrable_const] at hI
    have hE : 0 < sqrt (2 * p.1) * Qr p := by positivity
    right
    rw [p2, abs_div, Profiles.E, abs_of_pos hE, lt_div_iff₀ hE, ns, Profiles.axialLag, mul_div_assoc', mul_div_cancel₀ _ $ ne_of_gt hXp, abs_div, abs_of_pos hLp, primitive, lt_div_iff₀ hLp]
    have h1 := abs_sub_abs_le_abs_sub (p.1 * Z h j P0 p.2) $ ∫ s in 0..p.1, Qr.axialSource h (s, p.2)
    rw [abs_sub_comm, abs_mul, abs_of_pos hXp] at h1
    have := (sqrt_lt' $ by norm_num).2 (by linarith only [hX.1.2] : 2 * p.1 < 15 ^ 2)
    linarith [ mul_le_mul_of_nonneg_left (L_le_one hsmall p.2) hE.le, mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) $ hJe p hX) $ sqrt_nonneg $ 2 * p.1, mul_le_mul_of_nonneg_right this.le $ le_trans (abs_nonneg _) $ hJe p hX,
      mul_le_mul_of_nonneg_left hX4 hnu.le, mul_lt_mul_of_pos_left (lt_of_not_ge fun hh ↦ hchi (hcut p.2 hya hh).le) hXp, (by
        field_simp at hCK ⊢
        linarith : 18 * (K / C) < 4 / Λ * (ν / 2))]
    contrapose!
    intro hy
    exact log_lt_log (div_pos hXp hX0) $ div_lt_div_of_pos_right (by linarith [lt_of_le_of_lt hp1 hy]) hX0
  have hU q hq := hab (hGa hq) $ hJa q hq
  have hR : 0 < holdRadius r := mul_pos r.reference.radius0_pos $ exp_pos _
  have hF (p : Point) (hya : p.2 ∈ uIcc1) (hx : holdRadius r ≤ p.1) := by
    have hy : _ ≤ r.reference.logTime p.1 := (Input.le_logTime_iff _ $ lt_of_lt_of_le hR hx).mpr hx
    simpa [step_one r.widthA_pos hy, step_one r.widthU_pos
      $ le_trans (le_add_of_nonneg_right hT.le) hy] using physical_shears r hya $ le_trans r.start_le_hold hx
  have hff X (hX : X ∈ Icc r.holdRadius 110) η (hya : η ∈ uIcc1) := weightedGap_pos hR (g := fun t ↦ p1 P h (t, η)) (fun t ht ↦ by
    have htpos := lt_of_lt_of_le hR ht.1
    have hp : (t, η) ∈ holdSet := ⟨Icc_subset_Icc hR.le hX.2 ht, hya⟩
    have hm := rm hp
    have := (P.angularLag_hasDerivAt h hm htpos.ne' (physicalF_positive hm htpos.le).ne').differentiableAt
    constructor
    simp only [p1]
    fun_prop
    have hls : logSlope P (t, η) = 3 / 5 := by
      rw [logSlope_eq_shear, (hF _ hya ht.1).1]
      norm_num
    have he := p1_equation P hm htpos (physicalF_positive hm htpos.le).ne' h
    simp [hls] at he
    have hj := ball5 (le_of_eq_of_le abs_one $ by linarith) (hU _ hp) (normalized_history_bounds hU (fun q hq ↦ hab (hGb hq) $ hJb q hq) hp hm) $ le_trans (abs_sub_le ..) $ add_le_add (le_trans (hGc hp).le $ by linarith [(div_le_one hL).2 hM1]) $ hJd _ hp
    have hq := sourceQ_model P h j σ hL.ne' (φ := 1) (by norm_num) (t, η) (θ := 1) (Y := 1)
      (r := -2 / 5) $ by
        unfold logSlope at hls
        linarith only [hls]
    have h1 := (abs_lt.mp $ hpert (⟨η, hya⟩, ⟨_, hj⟩) _
      $ lt_of_eq_of_lt (norm_of_nonneg $ by positivity) $ (one_div_lt hL htq).2 $ by linarith).1
    have h2 := habs Λ hM0' (⟨η, hya⟩, ⟨_, hj⟩)
    simp [qJets] at h1 h2 hq
    rw [he, le_div_iff₀ $ L_pos hsmall hya]
    nlinarith only [L_le_one hsmall η, le_trans ((Y.logTime_le_iff $ by norm_num).1 $ le_add_of_le_of_nonneg (le_add_of_nonneg_right hT.le) hT.le) ht.1,
      h1, h2, hq]) (by simpa [projection, (hF (holdRadius r, η) hya le_rfl).2] using (hbh (holdRadius r, η) hya r.start_le_hold le_rfl).projection_positive) hX.1
  refine ⟨r, hInitial r rfl a2.le,
    fun p hya hX ↦ ?_, hff, hcon⟩
  rcases le_total p.1 r.holdRadius with hend | hend
  exact hbh p hya hX.1 hend
  simp [IsRelaxed, hF _ hya hend]
  exact zero_axial_relaxed (by norm_num) (by norm_num) $ hff _ ⟨hend, hX.2⟩ _ hya
end ActivationContinuation

end NavierStokes
namespace NavierStokes
open Filter Function MeasureTheory Set NaturalAxisCoefficients NaturalAxisData NaturalEntrance OutgoingProfile Real ReferenceJetBounds ReferencePath TransitionRamp
-- === NavierStokes.ShapeTransition ===
namespace ShapeTransition
open OutgoingSchedule SmoothParameterIntegral
variable {B Xi K P X a : ℝ} (T : ℝ) (li : Rfn) (p : R2) (eta : ℝ)
def logShape := log $ shape eta
theorem logShape_contDiff : Sm logShape :=
  shape_contDiff.log fun eta ↦ ne_of_gt $ shape_pos eta
def blend :=
  (1 - sigma (p.1 / T)) * li p.2 +
    sigma (p.1 / T) * logShape p.2
def logProfile C T li p :=
  -log C + p.1 / 10 + blend T li p
def angular C T li p :=
  exp $ logProfile C T li p
theorem logProfile_hasDerivAt :
    HasDerivAt (fun s ↦ logProfile C T li (s, eta))
      (1 / 10 + deriv sigma (y / T) / T * (logShape eta - li eta)) y := by
  have hc := (sigma_contDiff.differentiable $ by simp).differentiableAt.hasDerivAt.comp y $ (hasDerivAt_id' y).div_const T
  convert! (((hasDerivAt_id' y).div_const 10).const_add $ -log C).add $ ((hc.const_sub 1).mul_const $ li eta).add $ hc.mul_const $ logShape eta using 1
  ring
open OutgoingTail in
theorem exists_duration B (hB : 0 ≤ B) :
    ∃ T, 0 < T ∧ ∀ li C y eta,
      |li eta| ≤ B → |logShape eta| ≤ B →
      1 / 2 + deriv (fun s ↦ logProfile C T li (s, eta)) y ∈ Icc (11 / 20) (13 / 20) := by
  have := stepBound_ge_one
  use 1 + 40 * stepBound * B, by positivity
  intro li C y eta h1 h2
  rw [(logProfile_hasDerivAt ..).deriv]
  generalize y / _ = u
  constructor
  all_goals
    field_simp
    nlinarith [abs_le.mp h1, abs_le.mp h2, sigma_derivative_nonneg u, sigma_derivative_le u]
def resetRadius (Xi C P : ℝ) := Xi * (C * P) ^ 10
def separation T C P := exp T / (C * P) ^ 10
theorem resetRadius_mul_separation {T} (hCP : C * P ≠ 0) :
    resetRadius Xi C P * separation T C P = Xi * exp T := by
  unfold resetRadius separation
  grind
theorem separation_tendsto (hP : 0 < P) :
    Tendsto (separation T · P) atTop $ 𝓝 0 :=
  tendsto_const_nhds.div_atTop $ (tendsto_pow_atTop $ by norm_num).comp $ tendsto_id.atTop_mul_const hP
variable (Gi A : Rfn) (p : R2)
def restore :=
  (1 - sigma (p.1 + 8)) * Gi p.2 +
    sigma (p.1 + 8) * (4 * p.2)
def radialSwitch Xi T X :=
  if X ≤ Xi / 2 then 0 else sigma $ log (X / Xi) / T
def shapeField Xi T (li : Rfn) (old : R2 → ℝ)
    (p : R2) :=
  old p * exp (radialSwitch Xi T p.1 * (logShape p.2 - li p.2))
section
variable {T} (hXi : 0 < Xi) (hT : 0 < T)
include hXi hT
theorem radialSwitch_zero (hX : X ≤ Xi) :
    radialSwitch Xi T X = 0 := by
  unfold radialSwitch
  split_ifs
  rfl
  exact sigma_zero $ div_nonpos_of_nonpos_of_nonneg (by bound) hT.le
theorem radialSwitch_eq (hX : 0 < X) :
    radialSwitch Xi T X = sigma (log (X / Xi) / T) := by
  unfold radialSwitch
  split_ifs
  exact .symm $ sigma_zero $ div_nonpos_of_nonpos_of_nonneg (by bound) hT.le
  rfl
theorem radialSwitch_contDiff :
    Sm $ radialSwitch Xi T :=
  contDiff_iff_contDiffAt.2 fun X ↦ (lt_or_ge X Xi).elim (fun hX ↦ contDiffAt_const.congr_of_eventuallyEq $ (eventually_lt_nhds hX).mono fun Y hY ↦ radialSwitch_zero hXi hT hY.le) fun hX ↦ .congr_of_eventuallyEq (by fun_prop (disch := grind)) $ (eventually_gt_nhds $ lt_of_lt_of_le hXi hX).mono fun Y hY ↦ radialSwitch_eq hXi hT hY
end
variable {F : R2 → ℝ}
theorem product_jet_bound {f g : Rfn} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {n eta A} (hfb : ∀ k ≤ n, |iteratedDeriv k f eta| ≤ A)
    (hgb : ∀ k ≤ n, |iteratedDeriv k g eta| ≤ B) :
    |iteratedDeriv n (fun e ↦ f e * g e) eta| ≤ 2 ^ n * A * B := by
  simp [← norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv] at *
  exact JetBounds.smul_jet_bound_at hf.contDiffAt hg.contDiffAt le_rfl hfb hgb
def rawVec R r (u f : R2 → ℝ) eta i :=
  ∫ x in 0..r, (fun p ↦ ![u p, 2 * sqrt R * p.1 * f p, 2 * sqrt R * p.1 * (u p * f p), u p ^ 2 - R * p.1 * f p ^ 2, R * f p ^ 2] i) (x, eta)
def idealWeightI r :=
  ∫ x in 0..r, sqrt (2 * x) * x ^ (1 / 10 : ℝ)
def idealWeightS r :=
  ∫ x in 0..r, x ^ (1 / 5 : ℝ) / 2
def idealWeightP r :=
  ∫ x in 0..r, x ^ (1 / 5 : ℝ) / (2 * x)
def idealVec (A : Rfn) r eta :=
  ![r * (4 * eta), idealWeightI r * A eta, idealWeightI r * (4 * eta * A eta),
    r * (4 * eta) ^ 2 - idealWeightS r * A eta ^ 2, idealWeightP r * A eta ^ 2]
section
variable {b} (hab : a ≤ b) (hF : ∀ x ∈ Icc a b, ∀ e, SmAt F (x, e))
include hab hF
theorem smooth_parameter_interval :
    Sm (fun e ↦ ∫ x in a..b, F (x, e)) ∧
    ∀ n e, iteratedDeriv n (fun q ↦ ∫ x in a..b, F (x, q)) e =
      ∫ x in a..b, iteratedDeriv n (fun q ↦ F (x, q)) e := by
  have h := intervalTaylor (F := fun e x ↦ F (x, e)) isOpen_univ hab fun e _ x hx ↦ by
    have := hF x hx e
    unfold SmAt at *
    fun_prop
  use contDiffOn_univ.1 h.contDiffOn
  intro n e
  rw [iteratedDeriv_eq_iteratedFDeriv, ← (hasFTaylorSeriesUpToOn_univ_iff.1 h).eq_iteratedFDeriv $ nat_le_infty n]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℝ).symm.toLinearIsometry.intervalIntegral_comp_comm _).symm
theorem integral_jet_bound_on n eta B (hB : ∀ x ∈ Ioc a b, |iteratedDeriv n (fun e ↦ F (x, e)) eta| ≤ B) :
    |iteratedDeriv n (fun e ↦ ∫ x in a..b, F (x, e)) eta| ≤ B * (b - a) :=
  (smooth_parameter_interval hab hF).2 n eta ▸ integral_norm_bound hab hB
end
def restoreDefect :=
  (1 - sigma (log p.1 + 8)) * (Gi p.2 - 4 * p.2)
def restoreDensityJ :=
  (sqrt (2 * p.1) * p.1 ^ (1 / 10 : ℝ)) * (restoreDefect Gi p * A p.2)
def restoreDensityS :=
  restoreDefect Gi p * (restoreDefect Gi p + 2 * (4 * p.2))
attribute [local simp] restoreDefect
theorem restore_local_smooth {Gi A} (hGi : Sm Gi) (hA : Sm A) (hr : 0 < r) i x (hx : x ∈ Icc r b) e :
    SmAt (fun p ↦ ![restoreDefect Gi p, 0, restoreDensityJ Gi A p, restoreDensityS Gi p, 0] i) (x, e) := by
  unfold SmAt restoreDensityJ restoreDensityS
  fin_cases i
  all_goals
    simp
    fun_prop (disch := grind)
def restoreVec Gi A a b eta i :=
  ∫ x in a..b, ![restoreDefect Gi (x, eta), 0, restoreDensityJ Gi A (x, eta), restoreDensityS Gi (x, eta), 0] i
def resetVector R r b u f Gi A :=
  rawVec R r u f - idealVec A r + restoreVec Gi A r b
theorem idealVec_smooth {A} (hA : Sm A) : Sm $ idealVec A r :=
  contDiff_pi' fun i ↦ by
    unfold idealVec
    fin_cases i
    all_goals
      simp
      fun_prop
theorem rawVec_integrand R (hu : Sm u) (hf : Sm f) i : ContDiff ℝ ∞ fun p : R2 ↦ ![u p, 2 * sqrt R * p.1 * f p, 2 * sqrt R * p.1 * (u p * f p), u p ^ 2 - R * p.1 * f p ^ 2, R * f p ^ 2] i := by
  fin_cases i
  all_goals
    simp
    fun_prop
theorem resetParts_smooth (hr : 0 < r) (hrb : r ≤ b) {Gi A} (hu : Sm u) (hf : Sm f) (hGi : Sm Gi) (hA : Sm A) :
    Sm (rawVec R r u f) ∧ Sm (idealVec A r) ∧ Sm (restoreVec Gi A r b) :=
  ⟨contDiff_pi' fun i ↦ (smooth_parameter_interval hr.le fun _ _ _ ↦ (rawVec_integrand _ hu hf i).contDiffAt).1, idealVec_smooth hA, contDiff_pi' fun i ↦ (smooth_parameter_interval hrb $ restore_local_smooth hGi hA hr i).1⟩
variable (n : ℕ)
def vanishingDebtBound B K L KA (r : ℝ) C :=
  (B + 2 * (L + 1) * K * (1 + 2 ^ n * B) + 2 ^ n * (B ^ 2 + L * K ^ 2 + 8 * KA + 16 + KA ^ 2 / 2) + 4 + 2 * KA) * r +
    2 ^ n * L * K ^ 2 / C ^ 2 + 2 ^ n * KA ^ 2 * 5 / 2 * r ^ (1 / 5 : ℝ)
def restorationBound (KA delta : ℝ) :=
  delta * (1 + 2 ^ n * (2 * KA + delta + 8))
theorem resetVector_jet_bound {L} (hR : 0 ≤ R) (hr : 0 < r) (hrb : r ≤ b) (hb : b ≤ 1) (hRL : R * r = L) (hK : 0 ≤ K) (hC : 1 ≤ C) (hKA : 0 ≤ KA) (hd : 0 ≤ delta) {Gi A} (hu : Sm u) (hf : Sm f) (hGi : Sm Gi) (hA : Sm A) n eta (heta : eta ∈ uIcc1) (hub : ∀ x ∈ Ioc 0 r, ∀ k ≤ n, |iteratedDeriv k (fun e ↦ u (x, e)) eta| ≤ B) (hfb : ∀ x ∈ Ioc 0 r, ∀ k ≤ n, |iteratedDeriv k (fun e ↦ f (x, e)) eta| ≤ K / C) (habound : ∀ k ≤ n, |iteratedDeriv k A eta| ≤ KA) (hdef : ∀ k ≤ n, |iteratedDeriv k (fun e ↦ Gi e - 4 * e) eta| ≤ delta) :
    ‖jDeriv n (-resetVector R r b u f Gi A) eta‖ ≤
      vanishingDebtBound n B K L KA r C + restorationBound n KA delta := by
  subst hRL
  have hr' := le_of_lt hr
  have hgb k (_ : k ≤ n) : |iteratedDeriv k (4 * ·) eta| ≤ 4 := by
    rcases k with _ | _ | k
    all_goals simp [iteratedDeriv_succ', abs_le.2 heta]
  choose h1 h2 h3 using resetParts_smooth hr hrb hu hf hGi hA
  have hn := nat_le_infty n
  have hv {d : ℝ → Fin 5 → ℝ} (hd : Sm d) : ‖jDeriv n d eta‖ ≤ ∑ i, |iteratedDeriv n (d · i) eta| := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (pi_norm_le_iff_of_nonempty _).2 fun i ↦ le_of_eq_of_le (congrArg (‖· 1‖) ((ContinuousLinearMap.proj i).iteratedFDeriv_comp_left hd.contDiffAt hn).symm) $ Finset.single_le_sum (by simp) $ by simp
  have hsq {g : Rfn} {M} (h : ∀ k ≤ n, |iteratedDeriv k g eta| ≤ M) (hg : ContDiff ℝ ∞ g := by fun_prop) : |iteratedDeriv n (g · ^ 2) eta| ≤ 2 ^ n * M ^ 2 := by
    simpa [pow_two, mul_assoc] using product_jet_bound hg hg h h
  have hcm {g : Rfn} {c W M k} (hc : |c| ≤ W) (hg : |iteratedDeriv k g eta| ≤ M) : |iteratedDeriv k (c * g ·) eta| ≤ W * M := by
    rw [iteratedDeriv_const_mul_field, abs_mul]
    gcongr
    grind
  have hI {M} i := integral_jet_bound_on hr' (fun _ _ _ ↦ (rawVec_integrand R hu hf i).contDiffAt) n eta M
  have hw : ∀ x ∈ Ioc 0 1, |sqrt (2 * x) * x ^ (1 / 10 : ℝ)| ≤ 2 := fun x ⟨h0, h1⟩ ↦ by
    grw [abs_of_nonneg $ by positivity, rpow_le_one h0.le h1, h1]
    all_goals norm_num [sqrt_le_iff]
  have hfK x hx k hk := le_trans (hfb x hx k hk) $ div_le_self hK hC
  have hW := integral_norm_bound hr' fun x hx ↦ hw x $ Ioc_subset_Ioc_right (by linarith) hx
  have hR2 : ∀ x ∈ Ioc 0 r, |2 * sqrt R * x| ≤ 2 * (R * r + 1) := fun x ⟨h0, h1⟩ ↦ by
    grw [abs_of_nonneg $ by positivity, h1]
    nlinarith [sq_sqrt hR, sq_nonneg $ sqrt R - 1]
  have hdb x k (hk : k ≤ n) := hcm (abs_sub_le_of_nonneg_of_le zero_le_one le_rfl (sigma_nonneg $ log x + 8) $ sigma_le_one _) (hdef k hk)
  have hJ i := integral_jet_bound_on hrb (restore_local_smooth hGi hA hr i) n eta
  grw [jDeriv, iteratedFDeriv_neg_apply, norm_neg, resetVector, iteratedFDeriv_add_apply, iteratedFDeriv_sub_apply, norm_add_le, norm_sub_le, hv h1, hv h2, hv h3]
  simp [Fin.sum_univ_five, restoreVec, -restoreDefect]
  apply le_trans (add_le_add_three (add_le_add_three (add_le_add_three (hI 0 (hub · · n le_rfl))
    (hI 1 fun x hx ↦ hcm (hR2 x hx) $ hfK x hx n le_rfl)
    $ hI 2 fun x hx ↦ hcm (hR2 x hx) $ product_jet_bound ?_ ?_ (hub x hx) $ hfK x hx)
    (hI 3 fun x hx ↦ le_trans (le_of_eq_of_le (congrArg abs $ iteratedDeriv_fun_sub ?_ ?_) $ abs_sub _ _) $ add_le_add (hsq $ hub x hx) $ hcm (by grw [abs_of_nonneg $ mul_nonneg hR hx.1.le, hx.2]) $ hsq $ hfK x hx)
    $ hI 4 fun x hx ↦ hcm le_rfl $ hsq $ hfb x hx)
    (add_le_add_three (add_le_add_three (hcm le_rfl $ hgb n le_rfl)
    (hcm hW $ habound n le_rfl)
    $ hcm hW $ product_jet_bound ?_ hA hgb habound)
    (le_trans (le_of_eq_of_le (congrArg abs $ iteratedDeriv_fun_sub ?_ ?_) $ abs_sub _ _) $ add_le_add (hcm le_rfl $ hsq hgb) $ hcm (integral_norm_bound hr' fun x ⟨h0, h1⟩ ↦ by
      grw [abs_of_nonneg $ by positivity, rpow_le_one h0.le (by linarith)]
      norm_num) $ hsq habound)
    $ hcm (by
      rw [idealWeightP, intervalIntegral.integral_congr (g := (· ^ (1 / 5 - 1 : ℝ) / 2)) fun x hx ↦ by
        dsimp only
        rw [rpow_sub' (uIcc_of_le hr' ▸ hx).1 $ by norm_num, rpow_one]
        field_simp, intervalIntegral.integral_div, integral_rpow $ .inl $ by norm_num]) $ hsq habound)
    (add_le_add_three (hJ 0 _ fun x _ ↦ hdb x n le_rfl)
    (hJ 2 _ fun x hx ↦ hcm (hw x $ Ioc_subset_Ioc hr' hb hx) $ product_jet_bound ?_ hA (hdb x) habound)
    (hJ 3 _ fun x _ ↦ product_jet_bound ?_ ?_ (hdb x) fun k hk ↦ by
      dsimp
      grw [iteratedDeriv_fun_add (ContDiffAt.of_le (by fun_prop) $ nat_le_infty k) $ by fun_prop, abs_add_le, hdb x k hk, iteratedDeriv_const_mul_field, abs_mul, hgb k hk])))
  grw [show b - r ≤ 1 by linarith]
  unfold vanishingDebtBound restorationBound
  simp [div_eq_mul_inv, mul_pow, abs_of_pos hr, abs_of_nonneg hR, abs_rpow_of_nonneg hr']
  linarith
  all_goals first | fun_prop | (dsimp; fun_prop) | exact .of_le (by first | fun_prop | exact (h1.sub h2).contDiffAt) hn
theorem vanishingDebtBound_tendsto B K L KA T (hP : 0 < P) :
    Tendsto (fun C ↦ vanishingDebtBound n B K L KA (separation T C P) C)
      atTop $ 𝓝 0 := by
  have hs := separation_tendsto T hP
  simpa [vanishingDebtBound, div_eq_mul_inv] using ((hs.const_mul _).add $ (tendsto_inv_atTop_zero.pow 2).const_mul _).add $ ((continuousAt_rpow_const 0 5⁻¹ $ by norm_num).tendsto.comp hs).const_mul _
end ShapeTransition
-- === NavierStokes.NominalProfile ===
namespace NominalProfile
open FiveProfileMoments HeatedOutgoing IntegrableOn ProfileHistories ShapeTransition StockReference Metric
open OutgoingDilation (after_pulse integral_dilate_Ioc integrable_dilate_Ioc powerH pulseEndRadius patchClock_after_hold)
open OutgoingSchedule (shape shape_contDiff shape_pos sigma sigma_one)
open intervalIntegral (integral_of_le integral_Ioi_sub_Ioi)
variable {B a x X : ℝ} {i}
abbrev Field := Point → ℝ
abbrev Debt := FiveProfileMoments.Debt
abbrev Coeff := FiveProfileMoments.Coeff
variable (F : Profile)
structure AxisPreparation j where
  delta : ℝ
  sigma : ℝ
  delta_pos : 0 < delta
  sigma_pos : 0 < sigma
  inputs : AnalyticInputs F.h j sigma F.axisDatum
  scaleBound : ℝ
  scaleBound_pos : 0 < scaleBound
structure AxisStage where
  j : ℝ
  small : SmallParameters F.h j
  preparation : AxisPreparation F j
  scale : ℝ
  normalization : ℝ
  scale_large : preparation.scaleBound ≤ scale
  normalization_large :
    entranceNormalization preparation.inputs scale preparation.delta ≤ normalization
  chosenNatural : EntranceProfile preparation.inputs scale normalization
namespace AxisStage
variable {F : Profile} (A : AxisStage F)
theorem scale_pos : 0 < scale A := lt_of_lt_of_le A.preparation.scaleBound_pos A.scale_large
theorem normalization_pos : 0 < normalization A :=
  lt_of_lt_of_le (exp_pos _) $ le_trans (entranceNormalization_ge _
    A.scale_pos A.preparation.delta_pos) A.normalization_large
def natural :=
  chosenNatural A
def referenceInput :=
  Input.ofNatural A.scale_pos A.natural.profile.family
def activation δ (hdq : 0 < δ)
    (hdsmall : 2 * δ < rampLimit) :=
  ofNatural A.natural.profile.family A.scale_pos A.small hdq hdsmall
    F.axisDatum_contDiff
end AxisStage
def Xi : ℝ := 110
def matchingRadius C :=
  resetRadius Xi C F.P
def matchFraction := exp $ -5
theorem Xi_pos : 0 < Xi := by norm_num [Xi]
theorem matchingRadius_pos (hC : 0 < C) : 0 < matchingRadius F C :=
  mul_pos Xi_pos $ pow_pos (mul_pos hC F.P_pos) 10
theorem matchFraction_pos : 0 < matchFraction := exp_pos _
theorem matchFraction_lt_one : matchFraction < 1 := by norm_num [matchFraction]
def resetPatch : Patch := ⟨
  exp $ -6,
  exp $ -5,
  exp_pos _,
  by norm_num⟩
section
variable (eta : ℝ)
def idealAmplitude :=
  F.P * shape eta
def idealU := 4 * eta
def idealE (p : Point) :=
  idealAmplitude F p.2 * p.1 ^ (1 / 10 : ℝ)
theorem idealAmplitude_pos : 0 < idealAmplitude F eta :=
  mul_pos F.P_pos $ shape_pos eta
theorem idealAmplitude_smooth : Sm $ idealAmplitude F :=
  contDiff_const.mul shape_contDiff
theorem idealU_smooth : Sm idealU := contDiff_const.mul contDiff_id
structure ResetSolver where
  solve : Coeff → Coeff
  radius : ℝ
  bound : ℝ
  radius_pos : 0 < radius
  bound_pos : 0 < bound
  smooth : SmOn solve $ ball 0 radius
  equation : ∀ q ∈ ball 0 radius,
    normalizedMap resetPatch (1 / 10) (solve q) = q
  positive : ∀ q ∈ ball 0 radius, ∀ x, 0 < x →
    0 < x ^ (1 / 10 : ℝ) + e resetPatch (solve q) x
  norm_bound : ∀ q ∈ ball 0 radius, ‖solve q‖ ≤ bound * norm q
def resetSolver : ResetSolver := Classical.choice $ by
  choose g r C h using exists_normalized_repair resetPatch (1 / 10) $ by norm_num [GoodExponent]
  use g, r, C
  all_goals grind
variable (debt : ℝ → Debt) (eta : ℝ)
def normalizedDebt :=
  FiveProfileMoments.normalizedDebt (idealAmplitude F eta) (idealU eta) $ debt eta
def resetCoefficients :=
  resetSolver.solve $ normalizedDebt F debt eta
def SmallDebt :=
  ‖normalizedDebt F debt eta‖ < resetSolver.radius
def density (U E : Rfn) (x : ℝ) : Debt :=
  ![U x, sqrt (2 * x) * E x, U x * sqrt (2 * x) * E x,
    U x ^ 2 - E x ^ 2 / 2, E x ^ 2 / (2 * x)]
variable (U E : Field) (debt : ℝ → Debt) (p : Point)
def moments r eta :=
  fun i ↦ ∫ x in Ioc 0 r, density (fun x ↦ U (x, eta)) (fun x ↦ E (x, eta)) x i
abbrev dens eta x := density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x
def correctedU :=
  U p + idealAmplitude F p.2 * u resetPatch (resetCoefficients F debt p.2) p.1
def correctedE :=
  E p + idealAmplitude F p.2 * e resetPatch (resetCoefficients F debt p.2) p.1
end
attribute [local simp] density
def restoredU XR (old : Field) (p : Point) :=
  let s := radialSwitch (XR * exp (-8)) 1 p.1
  (1 - s) * old p + s * idealU p.2
theorem restoredU_scaled (hXR : 0 < XR) (hx : 0 < x) :
    restoredU XR old (XR * x, eta) = restore (fun _ ↦ old (XR * x, eta)) (log x, eta) := by
  unfold restoredU restore idealU
  simp_all [radialSwitch_eq
    (mul_pos hXR $ exp_pos _) one_pos, mul_div_mul_left _ _ hXR.ne', log_div hx.ne' (exp_pos _).ne']
def splice r (inner outer : Field) (p : Point) :=
  if p.1 ≤ r then inner p else outer p
section
variable (C T li) (oldf oldU : Field) (p : Point)
def preparedE :=
  sqrt (2 * (matchingRadius F C * p.1)) *
    shapeField Xi T li oldf (matchingRadius F C * p.1, p.2)
def preparedU :=
  restoredU (matchingRadius F C) oldU (matchingRadius F C * p.1, p.2)
def baseU :=
  splice matchFraction (preparedU F C oldU) F.U
def baseE :=
  splice matchFraction (preparedE F C T li oldf) F.E
def actualDebt
    eta :=
  moments F.U F.E matchFraction eta -
    moments (baseU F C oldU) (baseE F C T li oldf) matchFraction eta
def joinedU :=
  correctedU F (baseU F C oldU) $ actualDebt F C T li oldf oldU
def joinedE :=
  correctedE F (baseE F C T li oldf) $ actualDebt F C T li oldf oldU
structure Controls {F} (A : AxisStage F) where
  referenceWidth : ℝ
  referenceWidth_pos : 0 < referenceWidth
  referenceWidth_small : 2 * referenceWidth < rampLimit
  activationTime : ℝ
  activationTime_pos : 0 < activationTime
  activationTime_le : activationTime ≤ referenceWidth
  kappa : ℝ
  kappa_le_one : kappa ≤ 1
  axialWidth : ℝ
  axialWidth_pos : 0 < axialWidth
  angularWidth : ℝ
  angularWidth_pos : 0 < angularWidth
  before_big : referenceWidth ≤
    (A.activation referenceWidth referenceWidth_pos referenceWidth_small).bigTime
  finish : (A.activation referenceWidth referenceWidth_pos referenceWidth_small).bigTime +
    axialWidth + angularWidth ≤
      (A.activation referenceWidth referenceWidth_pos referenceWidth_small).finalTime
  shapeTime : ℝ
  shapeTime_pos : 0 < shapeTime
def scaledDomain (D : RadialDomain) (R : ℝ) :
    RadialDomain := ⟨
  {p | (R * p.1, p.2) ∈ D.carrier},
  D.isOpen.preimage $ by fun_prop,
  fun p hp t ht ↦ by simpa [mul_left_comm] using D.scale_mem _ hp t ht⟩
variable {D} (P : Profiles D)
def regularDensity (p : Point) : Debt :=
  ![P.U p, P.H p, P.transportDensity p, P.energyDensity p, P.f p ^ 2]
open Profiles in
theorem regularDensity_smooth :
    SmOn (regularDensity P · i) D.carrier := by
  fin_cases i
  exact U_smooth P
  exact H_smooth P
  exact transportDensity_smooth P
  exact energyDensity_smooth P
  exact P.f_smooth.pow 2
theorem regularDensity_integrable (hp : (r, eta) ∈ D.carrier) i :
    IntegrableOn (fun x ↦ regularDensity P (x, eta) i) $ Ioc 0 r :=
  (radial_slice_intervalIntegrable (regularDensity_smooth P) hp).1
theorem regularDensity_eq (hx : 0 < x) eta :
    density (fun t ↦ P.U (t, eta)) (fun t ↦ P.E (t, eta)) x = regularDensity P (x, eta) := by
  unfold regularDensity Profiles.transportDensity Profiles.energyDensity Profiles.H Profiles.E
  simp
  grind
end
theorem outgoing_manuscript_rows (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    moments F.U F.E r = idealVec (idealAmplitude F) r := by
  ext eta i
  apply (setIntegral_congr_fun measurableSet_Ioc fun x ⟨h0, h1⟩ ↦ by simp [F.U_ideal, F.E_ideal, h0, le_trans h1 hr1, mul_pow, ← rpow_mul_natCast h0.le]; rfl).trans
  unfold idealVec idealWeightI idealWeightS idealWeightP idealAmplitude
  fin_cases i
  all_goals
    simp_all [integral_of_le, ← integral_mul_const]
    try grind
  rw [integral_sub continuous_const.integrableOn_Ioc $ Continuous.integrableOn_Ioc _]
  simp_all
  grind
  fun_prop (disch := norm_num)
theorem splice_smoothOn (hV : IsOpen V) (hi : SmOn φ V) (hG : Sm G)
    (he : ∀ p ∈ V, matchFraction < p.1 → p.1 ≤ 1 → φ p = G (log p.1, p.2)) (hp : p ∈ V) :
    SmAt (splice matchFraction φ fun p ↦ G (log p.1, p.2)) p := by
  by_cases hb : p.1 < 1
  apply (hi.contDiffAt_open hV hp).congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hp, continuousAt_fst.eventually_lt continuousAt_const hb] with q hq hqb
  grind [splice]
  refine .congr_of_eventuallyEq ?_ $ (continuousAt_const.eventually_lt continuousAt_fst $ lt_of_lt_of_le matchFraction_lt_one $ le_of_not_gt hb).mono fun q hq ↦ ite_eq_right $ not_le_of_gt hq
  fun_prop (disch := grind)
theorem outgoing_density_integrable eta r i :
    IntegrableOn (fun x ↦ density (fun t ↦ F.U (t, eta)) (fun t ↦ F.E (t, eta)) x i)
      $ Ioc 0 r := by
  rcases eq_or_ne i 4 with rfl | h
  exact mono_set (congr_fun ((F.canonicalKernel_integrable eta).div_const 2) (fun x _ ↦ by
    unfold Profile.canonicalKernel
    simp
    ring) measurableSet_Ioi) Ioc_subset_Ioi_self
  have := F.logE_contDiff.continuous
  have := F.logU_contDiff.continuous
  apply ((congr_fun (Continuous.integrableOn_Ioc _) (fun x _ ↦ by simp_all [F.U_ideal, F.E_ideal]; rfl) measurableSet_Ioc).union $ ContinuousOn.integrableOn_Icc _).mono_set $ Ioc_subset_Ioc_union_Icc (b := 1)
  all_goals fin_cases i
  all_goals simp_all [Profile.E, Profile.U]
  all_goals fun_prop (disch := grind)
section
variable (R : ℝ)
def dilateField (f : Field) (p : Point) := f (p.1 / R, p.2)
def dilationFactor : Debt := ![R, R * sqrt R, R * sqrt R, R, 1]
variable (hR : 0 < R) (U E : Field)
include hR
theorem density_dilate (hx : 0 < x) i :
      dilationFactor R i / R * dens U E eta (x / R) i =
    dens (dilateField R U) (dilateField R E) eta x i := by
  unfold dilateField dilationFactor
  fin_cases i
  all_goals
    simp [sqrt_div' _ hR.le]
    try field_simp
variable {R} in
theorem moments_dilate X eta :
    moments (dilateField R U) (dilateField R E) X eta =
      fun i ↦ dilationFactor R i * moments U E (X / R) eta i := by
  ext i
  unfold moments
  rw [← setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ density_dilate R hR U E hx.1 i, integral_const_mul, integral_dilate_Ioc (dens U E eta · i) R X hR]
  field_simp
end
theorem prefix_integral_split {f : Rfn} (hr : 0 ≤ r) (hrb : r ≤ b)
    (hf : IntegrableOn f $ Ioc 0 b) :
    (∫ x in Ioc 0 b, f x) = (∫ x in Ioc 0 r, f x) + ∫ x in Ioc r b, f x :=
  Ioc_union_Ioc_eq_Ioc hr hrb ▸ setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.mono_set $ Ioc_subset_Ioc_right hrb)
    $ hf.mono_set $ Ioc_subset_Ioc_left hr
theorem moments_propagate {U E} (ha : 0 ≤ a) (har : a ≤ r) (hU : ∀ i, IntegrableOn
      (fun x ↦ density (fun t ↦ U (t, eta)) (fun t ↦ E (t, eta)) x i) $ Ioc 0 r) (hV : ∀ i, IntegrableOn
      (fun x ↦ density (fun t ↦ V (t, eta)) (fun t ↦ G (t, eta)) x i) $ Ioc 0 r) (head : moments U E a eta = moments V G a eta) (tail : ∀ x, a < x → U (x, eta) = V (x, eta) ∧ E (x, eta) = G (x, eta)) :
    moments U E r eta = moments V G r eta := by
  ext i
  simp_all [moments, funext_iff, prefix_integral_split ha har]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by simp_all

open ActivationContinuation RampParameters in
def Controls.ofContinuation {F : Profile} A {N eps}
    (w : ContinuationWitness A.natural A.scale_pos A.small
      F.axisDatum_contDiff N eps) (T : ℝ) (hT : 0 < T) : Controls A := ⟨
  _,
  refTime_pos w.parameters,
  refTime_bound w.parameters,
  _,
  actTime_pos w.parameters,
  actTime_le w.parameters,
  _,
  le_of_lt w.parameters.kappa_lt_one,
  _,
  widthU_pos w.parameters,
  _,
  widthA_pos w.parameters,
  w.parameters.before_big,
  le_of_lt w.parameters.finish_before,
  T,
  hT⟩
theorem physical_band_in_parameterInterval (hetaq : eta ∈ uIcc1) :
    eta ∈ parameterInterval :=
  original_interval_interior hetaq
attribute [local simp] canonicalKernel
theorem heated_outgoing_density_integrable {F} (w : CompensationWitness F R B) (hetaq : eta ∈ parameterDomain) r i :
    IntegrableOn (fun x ↦ density (fun t ↦ U F R (t, eta))
      (fun t ↦ E F R w.coefficients (t, eta)) x i) $ Ioc 0 r := by
  have hb i := congr_fun ((integrable_dilate_Ioc _ R r w.radius_pos $ outgoing_density_integrable F eta _ i).const_mul _) (fun x hx ↦ density_dilate _ w.radius_pos _ _ hx.1 i) measurableSet_Ioc
  fin_cases i
  exact hb 0
  apply congr_fun ((hb 1).add $ (w.changeRow_spec eta 2 hetaq).1.mono_set Ioc_subset_Ioi_self) _ measurableSet_Ioc
  any_goals apply mono_set _ Ioc_subset_Ioi_self
  rotate_left
  apply congr_fun (w.angular_integrable eta) _ measurableSet_Ioi
  rotate_left
  exact w.energy_integrable eta hetaq
  apply congr_fun ((w.canonicalKernel_integrable eta hetaq).div_const 2) _ measurableSet_Ioi
  all_goals
    intro x _
    simp [changeRow, dilateField, OutgoingDilation.E, HeatedOutgoing.H]
    ring
theorem global_integral_replace_renormalized (b : Rfn) (hf : IntegrableOn f $ Ioc 0 a) (hg : IntegrableOn g $ Ioc 0 a) (hgb : IntegrableOn (g - b) $ Ioi 0) (head : (∫ x in Ioc 0 a, f x) = ∫ x in Ioc 0 a, g x) (tail : ∀ x, a < x → f x = g x) :
    IntegrableOn (f - b) (Ioi 0) ∧
      (∫ x in Ioi 0, f x - b x) = ∫ x in Ioi 0, g x - b x := by
  have h0 x (hx : x ∈ Ioi 0 \ Ioc 0 a) : f x - g x = 0 := by simp_all
  have hfg := (hf.sub hg).of_forall_sdiff_eq_zero measurableSet_Ioi h0
  use by simpa using hfg.add hgb, by simpa [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self h0, integral_sub hf hg, head] using integral_add hfg hgb
structure FiveMomentCertificate (U E : Field) (powerH : Rfn) (P0 eta : ℝ) : Prop where
  angular_zero : (∫ x in Ioi 0, sqrt (2 * x) * E (x, eta) - powerH x) = 0
namespace Controls
variable {F : Profile} {A : AxisStage F} (c : Controls A) {p : Point}
def reference :=
  A.activation c.referenceWidth c.referenceWidth_pos c.referenceWidth_small
def seedF :=
  physicalF c.reference c.activationTime c.kappa c.axialWidth c.angularWidth
def seedU :=
  physicalU c.reference c.activationTime c.kappa c.axialWidth
def initialShape :=
  endpointLog c.reference c.activationTime c.kappa c.axialWidth c.angularWidth A.normalization
def initialAxial :=
  endpointU c.reference c.activationTime c.kappa c.axialWidth
abbrev bU := baseU F A.normalization c.seedU
abbrev bE := baseE F A.normalization c.shapeTime c.initialShape c.seedF
theorem preparedU_ideal (hx : resetPatch.left < x) :
    preparedU F A.normalization oldU (x, eta) = 4 * eta := by
  have hx0 := lt_trans (exp_pos _) hx
  rw [preparedU, restoredU_scaled (matchingRadius_pos F A.normalization_pos) hx0, restore, sigma_one $ by linarith [(lt_log_iff_exp_lt hx0).mpr hx]]
  ring
theorem reference_before_big : 0 ≤ finalTime c.reference :=
  le_of_lt $ lt_trans (lt_of_lt_of_le c.referenceWidth_pos c.before_big) c.reference.finalTime_gt_bigTime
theorem activation_collar_le_Xi : 4 / A.scale * exp c.referenceWidth ≤ Xi := by
  have h := radius0_pos c.reference
  unfold reference at h
  have := exp_le_exp_of_le c.before_big
  rw [bigTime, exp_log, le_div_iff₀' h] at this
  exact le_trans this $ by norm_num [Xi]
  positivity
theorem seedF_smooth : SmOn c.seedF A.referenceInput.radialDomain.carrier :=
  physicalF_smooth c.activationTime_pos c.before_big c.axialWidth_pos c.angularWidth_pos
theorem seedU_smooth : SmOn c.seedU A.referenceInput.radialDomain.carrier :=
  physicalU_smooth c.activationTime_pos c.before_big c.axialWidth_pos c.angularWidth_pos
theorem seed_initial (hp : p.1 ≤ 4 / A.scale) :
    seedU c p = A.natural.profile.family.U p :=
  (ite_eq_left hp).trans $ ite_eq_left hp
section
variable (hetaq : p.2 ∈ parameterInterval)
include hetaq
theorem seedF_positive (hX : 0 ≤ p.1) :
    0 < seedF c p :=
  physicalF_positive (hsmall := A.small) ⟨lt_of_lt_of_le (by norm_num) $ mul_nonneg A.scale_pos.le hX, hetaq⟩ hX
theorem seed_activation
    (hp : p.1 ≤ 4 / A.scale * exp c.referenceWidth) :
    seedF c p = StressActivation.FromReference.f A.referenceInput
      c.activationTime c.kappa c.referenceWidth p ∧
    seedU c p = StressActivation.FromReference.U A.referenceInput
      c.activationTime c.kappa c.referenceWidth p :=
  physical_fields_eq_activation c.before_big c.axialWidth_pos c.angularWidth_pos hetaq hp
end
theorem initialShape_smooth : SmOn c.initialShape parameterInterval :=
  contDiffOn_const.add $ slice_smooth $ logAmplitude_smooth _ parameterInterval_open _ _ _ _
theorem initialAxial_smooth : SmOn c.initialAxial parameterInterval :=
  slice_smooth $ axialVelocity_smooth _ parameterInterval_open
theorem seed_held (hX : Xi ≤ X) (hetaq : eta ∈ parameterInterval) :
    shapeField Xi c.shapeTime c.initialShape c.seedF (X, eta) = angular A.normalization c.shapeTime c.initialShape (log $ X / Xi, eta) / sqrt (2 * X) ∧ seedU c (X, eta) = initialAxial c eta := by
  have hX0 := lt_of_lt_of_le Xi_pos hX
  have := radius0_pos c.reference
  have hr := not_le_of_gt $ lt_of_lt_of_le (lt_mul_of_one_lt_right this $ one_lt_exp_iff.2 c.referenceWidth_pos) $ le_trans c.activation_collar_le_Xi hX
  constructor
  unfold shapeField angular seedF initialShape physicalF logPoint logTime logProfile blend endpointLog
  rw [radialSwitch_eq Xi_pos c.shapeTime_pos hX0, sqrt_eq_rpow, rpow_def_of_pos $ by positivity, ← exp_sub]
  simp [hr]
  unfold reference at this ⊢
  rw [logAmplitude_hold _ _ _ parameterInterval_open c.angularWidth_pos c.finish _ hetaq, finalTime, show (220 : ℝ) = 2 * 110 by norm_num, ← exp_add]
  simp [log_div, log_mul, ne_of_gt hX0, ne_of_gt this, Xi]
  ring_nf
  swap
  apply (ite_eq_right hr).trans $ axialField_hold c.axialWidth_pos _ (axialStock_smooth _ parameterInterval_open) (le_trans (le_add_of_nonneg_right c.angularWidth_pos.le) c.finish) _ hetaq
  all_goals
    simp only [finalTime, logTime]
    gcongr
    exact hX
  rfl
def debt :=
  actualDebt F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
def normalizedE :=
  joinedE F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
def normalizedU :=
  joinedU F A.normalization c.shapeTime c.initialShape c.seedF c.seedU
abbrev patchI := Ioo resetPatch.left resetPatch.right
theorem corrected_unchanged (hp : p.1 ∉ patchI) :
    normalizedU c p = bU c p ∧ normalizedE c p = bE c p := by
  unfold normalizedU normalizedE joinedU joinedE correctedU correctedE
  simp_all [u_zero_outside, e_zero_outside]
section
attribute [local simp] baseU baseE splice
theorem joined_after_match (hp : matchFraction < p.1) :
    normalizedU c p = F.U p ∧ normalizedE c p = F.E p := by
  simp_all [corrected_unchanged c (not_le_of_gt hp ·.2.le)]
def radius (_c : Controls A) := matchingRadius F A.normalization
def separation := ShapeTransition.separation c.shapeTime A.normalization F.P
theorem separation_pos : 0 < separation c :=
  div_pos (exp_pos _) $ pow_pos (mul_pos A.normalization_pos F.P_pos) _
section
variable (p : Point)
def E := normalizedE c (p.1 / radius c, p.2)
def U := normalizedU c (p.1 / radius c, p.2)
def f :=
  if p.1 ≤ Xi then seedF c p else E c p / sqrt (2 * p.1)
end
theorem radius_pos : 0 < radius c := matchingRadius_pos F A.normalization_pos
theorem radius_nonneg : 0 ≤ radius c := le_of_lt c.radius_pos
theorem physical_after_match (hp : radius c * matchFraction < p.1) :
    U c p = OutgoingDilation.U F c.radius p ∧ E c p = OutgoingDilation.E F c.radius p :=
  joined_after_match c $ (lt_div_iff₀' c.radius_pos).mpr hp
section
variable (hx : separation c ≤ x)
include hx
theorem shape_clock_after_Xi :
    Xi ≤ radius c * x :=
  le_trans (le_mul_of_one_le_right Xi_pos.le $ one_le_exp c.shapeTime_pos.le) $ resetRadius_mul_separation (mul_pos A.normalization_pos F.P_pos).ne' ▸ mul_le_mul_of_nonneg_left hx c.radius_nonneg
theorem preparedE_ideal (hetaq : eta ∈ parameterInterval) :
    preparedE F A.normalization c.shapeTime c.initialShape c.seedF (x, eta) = idealE F (x, eta) := by
  have hC := A.normalization_pos
  have hx0 := lt_of_lt_of_le c.separation_pos hx
  have hP := F.P_pos
  have hp := pow_pos (mul_pos hC hP) 10
  unfold preparedE
  erw [(seed_held c (shape_clock_after_Xi c hx) hetaq).1]
  unfold radius matchingRadius resetRadius angular logProfile blend
  simp [mul_assoc, mul_div_cancel_left₀ _ Xi_pos.ne', sigma_one $ (one_le_div c.shapeTime_pos).mpr $ (le_log_iff_exp_le $ by positivity).mpr $ (div_le_iff₀' hp).mp hx]
  unfold logShape idealE idealAmplitude Xi
  simp_all [exp_add, exp_neg, exp_log, shape_pos, rpow_def_of_pos, log_mul hp.ne' hx0.ne', add_div]
  field_simp
end
theorem base_restore_segment (hx : separation c ≤ x) (hxb : x ≤ matchFraction)
    (hetaq : eta ∈ parameterInterval) :
    baseU F A.normalization c.seedU (x, eta) = restore c.initialAxial (log x, eta) ∧
    baseE F A.normalization c.shapeTime c.initialShape c.seedF (x, eta) = idealE F (x, eta) :=
  ⟨(ite_eq_left hxb).trans $ (restoredU_scaled c.radius_pos $ lt_of_lt_of_le c.separation_pos hx).trans $ (seed_held c (shape_clock_after_Xi c hx) hetaq).2 ▸ rfl, (ite_eq_left hxb).trans $ preparedE_ideal c hx hetaq⟩
abbrev shapedF :=
  shapeField Xi c.shapeTime c.initialShape c.seedF
theorem before_restore (hX : p.1 ≤ radius c * exp (-8)) :
    U c p = seedU c p ∧ E c p = sqrt (2 * p.1) * shapedF c p := by
  have hp : _ ≤ resetPatch.left := le_trans ((div_le_iff₀' c.radius_pos).mpr hX) $ exp_le_exp_of_le $ by norm_num
  have hm : _ ≤ matchFraction := le_trans hp resetPatch.ordered.le
  have he := corrected_unchanged c (p := (_, p.2)) (not_lt_of_ge hp ·.1)
  have hR := matchingRadius_pos F A.normalization_pos
  unfold U E
  simp_all [preparedU, preparedE, radius, mul_div_cancel₀ _ hR.ne', restoredU, radialSwitch_zero (mul_pos hR $ exp_pos _) one_pos]
abbrev preparedDomain :=
  scaledDomain A.referenceInput.radialDomain c.radius
theorem preparedDomain_nonnegative (hX : 0 ≤ x)
    (hetaq : eta ∈ parameterInterval) : (x, eta) ∈ c.preparedDomain.carrier := ⟨by nlinarith [mul_nonneg c.radius_nonneg hX, A.referenceInput.scale_pos], hetaq⟩
abbrev preparedProfiles : Profiles c.preparedDomain := ⟨
  fun p ↦ sqrt c.radius * shapedF c (radius c * p.1, p.2),
  preparedU F A.normalization c.seedU,
  contDiffOn_const.mul $ (c.seedF_smooth.mul ((radialSwitch_contDiff Xi_pos c.shapeTime_pos).fst'.contDiffOn.mul $ logShape_contDiff.snd'.contDiffOn.sub $ c.initialShape_smooth.comp contDiffOn_snd fun _ hp ↦ hp.2).exp).comp
    (by fun_prop) fun _ ↦ id,
  (show SmOn (restoredU c.radius c.seedU) A.referenceInput.radialDomain.carrier by
      have := radialSwitch_contDiff (mul_pos c.radius_pos $ exp_pos $ -8) one_pos
      have := seedU_smooth c
      unfold restoredU SmOn idealU at *
      dsimp only
      fun_prop).comp
    (by fun_prop) fun _ ↦ id,
  0,
  fun _ _ ↦ contDiffAt_const⟩
theorem base_density_inner (hx : x ∈ Ioc 0 matchFraction) :
    regularDensity c.preparedProfiles (x, eta) i = dens (bU c) (bE c) eta x i := by
  simp_all [← regularDensity_eq _ hx.1 eta, Profiles.E, preparedE, radius, sqrt_mul' _ hx.1.le]
  ring_nf
theorem base_density_integrable (hetaq : eta ∈ parameterInterval) i :
    IntegrableOn (fun x ↦ density (fun t ↦ bU c (t, eta)) (fun t ↦ bE c (t, eta)) x i) $ Ioc 0 r :=
  ((congr_fun (regularDensity_integrable _ (preparedDomain_nonnegative c matchFraction_pos.le hetaq) i) (fun _ ↦ base_density_inner c) measurableSet_Ioc).union $ congr_fun ((outgoing_density_integrable F eta r i).mono_set $ Ioc_subset_Ioc_left matchFraction_pos.le) (fun x hx ↦ by simp [not_le_of_gt hx.1]) measurableSet_Ioc).mono_set Ioc_subset_Ioc_union_Ioc
end
theorem debt_smooth : SmOn (normalizedDebt F c.debt) parameterInterval :=
  normalizedDebt_contDiffOn (idealAmplitude_smooth F).contDiffOn idealU_smooth.contDiffOn ((outgoing_manuscript_rows F matchFraction_pos.le matchFraction_lt_one.le ▸ idealVec_smooth (idealAmplitude_smooth F)).contDiffOn.sub $ contDiffOn_pi' fun i ↦ ((primitive_smooth  $ regularDensity_smooth _).comp (contDiff_prodMk_right _).contDiffOn fun _ ↦ preparedDomain_nonnegative c matchFraction_pos.le).congr fun eta _ ↦ (setIntegral_congr_fun measurableSet_Ioc fun _ ↦ base_density_inner c).symm.trans (integral_of_le matchFraction_pos.le).symm) fun e _ ↦ ne_of_gt $ idealAmplitude_pos F e
theorem coefficients_smoothAt (hetaq : eta ∈ parameterInterval)
    (hs : SmallDebt F c.debt eta) : SmAt (resetCoefficients F c.debt) eta := (resetSolver.smooth.contDiffAt_open isOpen_ball $ mem_ball_zero_iff.2 hs).comp eta $ c.debt_smooth.contDiffAt_open parameterInterval_open hetaq
def admissibleDomain : RadialDomain := ⟨
  {p | p ∈ A.referenceInput.radialDomain.carrier ∧ SmallDebt F c.debt p.2},
  (c.debt_smooth.continuousOn.norm.comp continuous_snd.continuousOn fun _ ↦ And.right).isOpen_inter_preimage A.referenceInput.radialDomain.isOpen isOpen_Iio,
  fun p hp t ht ↦ ⟨RadialDomain.scale_mem _ p hp.1 t ht, hp.2⟩⟩
theorem admissible_nonnegative p (hX : 0 ≤ p.1)
    (hetaq : p.2 ∈ parameterInterval) (hs : SmallDebt F c.debt p.2) :
    p ∈ c.admissibleDomain.carrier :=
  ⟨⟨by nlinarith [A.referenceInput.scale_pos], hetaq⟩, hs⟩
theorem split_smoothAt (ha : SmAt m p) (hb : 0 < p.1 → SmAt n p) (hbg : ∀ {q}, 0 < q.1 → n q = sqrt (2 * q.1) * k q) (hg : ∀ q, q.1 ≤ Xi → k q = m q := by exact fun _ h ↦ ite_eq_left h) : SmAt k p := by
  by_cases hX : 0 < p.1
  apply ((hb hX).div (((contDiffAt_const (c := 2)).mul contDiffAt_fst).sqrt $ by positivity) $ by positivity).congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt continuousAt_fst hX] with q hq
  simp [hbg hq]
  field_simp
  apply ha.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually_lt continuousAt_const $ lt_of_le_of_lt (le_of_not_gt hX) Xi_pos] with q hq
  grind
variable (coef : ℝ → HeatedOutgoing.Coeff) (w : CompensationWitness F c.radius B) (hsep : separation c ≤ exp (-8))
section
variable {p : Point}
include hsep
section
variable (hetaq : eta ∈ parameterInterval)
include hetaq
theorem base_ideal :
    ∀ x ∈ patchI, bU c (x, eta) = idealU eta ∧ bE c (x, eta) = idealE F (x, eta) :=
  fun x ⟨h1, h2⟩ ↦ ⟨(ite_eq_left h2.le).trans $ preparedU_ideal h1, (base_restore_segment c (le_trans hsep $ le_trans (exp_le_exp_of_le $ by norm_num) h1.le) h2.le hetaq).2⟩
theorem corrected_density :
    dens (bU c) (bE c) eta x i +
        physicalDensity resetPatch (1 / 10) (idealAmplitude F eta) (idealU eta) (resetCoefficients F c.debt eta) x i =
      dens (normalizedU c) (normalizedE c) eta x i := by
  unfold normalizedU normalizedE joinedU joinedE correctedU correctedE debt
  rw [← (forall₂_and.1 $ base_ideal c hsep hetaq).elim $ local_profile_change _]
  unfold profileChangeDensity
  fin_cases i
  all_goals simp
  all_goals ring
end
theorem physical_before_Xi (hp : p.1 ≤ Xi) :
    U c p = seedU c p ∧ E c p = sqrt (2 * p.1) * seedF c p := by
  simpa [shapeField, radialSwitch_zero Xi_pos c.shapeTime_pos hp] using before_restore c $ le_trans hp $ shape_clock_after_Xi c hsep
section
variable (hX : 0 < p.1)
include hX
theorem E_eq_sqrt_mul_f : E c p = sqrt (2 * p.1) * f c p := by
  unfold f
  split_ifs with hp
  exact (physical_before_Xi c hsep hp).2
  field_simp
variable (hetaq : p.2 ∈ parameterInterval) (hs : SmallDebt F c.debt p.2)
include hetaq hs
theorem E_smoothAt : SmAt c.E p := by
  have := div_pos hX c.radius_pos
  have := splice_smoothOn (c.preparedDomain.isOpen.inter $ isOpen_lt continuous_const continuous_fst) (((((contDiffOn_const (c := 2)).mul contDiffOn_fst).sqrt fun p hp ↦ by grind).mul $ c.preparedProfiles.f_smooth.mono inter_subset_left).congr fun p hp ↦ by simp [preparedE, radius, sqrt_mul' _ hp.2.le]; ring) F.logE_contDiff (fun p hp hpr hpb ↦ (preparedE_ideal c (le_trans hsep $ le_trans (exp_le_exp_of_le $ by norm_num) hpr.le) hp.1.2).trans (F.E_ideal _ (lt_trans matchFraction_pos hpr) hpb).symm) ⟨preparedDomain_nonnegative c this.le hetaq, this⟩
  have := coefficients_smoothAt c hetaq hs
  have := idealAmplitude_smooth F
  unfold SmAt E normalizedE joinedE correctedE baseE e correction at *
  fun_prop
theorem E_positive
 : 0 < E c p := by
  have hX := div_pos hX c.radius_pos
  unfold E
  generalize p.1 / _ = y at *
  by_cases hpatch : y ∈ patchI
  change 0 < bE c _ + _
  rw [(base_ideal c hsep hetaq y hpatch).2, idealE, ← mul_add]
  exact mul_pos (idealAmplitude_pos F _) $ resetSolver.positive _ (mem_ball_zero_iff.2 hs) y hX
  rw [(corrected_unchanged c hpatch).2]
  unfold bE baseE splice
  have hRX := mul_pos c.radius_pos hX
  split_ifs
  exact mul_pos (by positivity) $ mul_pos (seedF_positive c hetaq hRX.le) $ exp_pos _
  apply F.E_pos
end
section
variable (hp : p ∈ A.referenceInput.radialDomain.carrier) (hs : SmallDebt F c.debt p.2)
include hp hs
omit hsep in
theorem U_smoothAt : SmAt c.U p := by
  have := splice_smoothOn (p := (p.1 / radius c, p.2)) c.preparedDomain.isOpen c.preparedProfiles.U_smooth F.logU_contDiff (fun p hp hpr hpb ↦ (preparedU_ideal $ lt_trans resetPatch.ordered hpr).trans (F.U_ideal _ (lt_trans matchFraction_pos hpr) hpb).symm) $ by simpa [scaledDomain, mul_div_cancel₀ _ c.radius_pos.ne'] using hp
  have := coefficients_smoothAt c hp.2 hs
  have := idealAmplitude_smooth F
  unfold SmAt U normalizedU joinedU correctedU baseU u correction at *
  fun_prop
theorem f_smoothAt : SmAt c.f p :=
  split_smoothAt (c.seedF_smooth.contDiffAt_open (RadialDomain.isOpen _) hp) (fun hX ↦ E_smoothAt c hsep hX hp.2 hs) $ E_eq_sqrt_mul_f c hsep
end
theorem normalized_density_integrable {r eta} (hetaq : eta ∈ parameterInterval) i :
    IntegrableOn (fun x ↦ density (fun t ↦ normalizedU c (t, eta)) (fun t ↦ normalizedE c (t, eta)) x i) $ Ioc 0 r :=
  congr_fun ((base_density_integrable c hetaq i).add $ (physicalDensity_integrable ..).integrableOn) (fun _ _ ↦ corrected_density c hsep hetaq) measurableSet_Ioc
section
variable {eta} (hetaq : eta ∈ parameterInterval) (hs : SmallDebt F c.debt eta)
include hetaq hs
theorem moments_at_match :
    moments c.normalizedU c.normalizedE matchFraction eta = moments F.U F.E matchFraction eta := by
  ext i
  unfold moments
  simp_rw [← corrected_density c hsep hetaq]
  rw [integral_add (base_density_integrable c hetaq i) (physicalDensity_integrable ..).integrableOn, setIntegral_eq_integral_of_forall_compl_eq_zero fun x (hx : x ∉ Ioc 0 matchFraction) ↦ congrFun (physicalDensity_zero_outside _ _ _ _ _ fun hp ↦ hx $ Ioc_subset_Ioc_left resetPatch.left_pos.le $ Ioo_subset_Ioc_self hp) i, (physicalDensity_eq ..).2, resetCoefficients, resetSolver.equation _ $ mem_ball_zero_iff.2 hs, normalizedDebt, physical_normalized_debt _ _ $ ne_of_gt $ idealAmplitude_pos F eta]
  unfold debt actualDebt moments
  simp
theorem physical_moments (hX : radius c * matchFraction ≤ X) :
    moments c.U c.E X eta = moments (OutgoingDilation.U F c.radius) (OutgoingDilation.E F c.radius) X eta := by
  apply (moments_dilate c.radius_pos ..).trans
  rw [moments_propagate matchFraction_pos.le ((le_div_iff₀' c.radius_pos).mpr hX) (normalized_density_integrable c hsep hetaq) (outgoing_density_integrable _ _ _) (moments_at_match c hsep hetaq hs) fun x hx ↦ joined_after_match c hx, ← moments_dilate c.radius_pos]
  rfl
end
def profiles
 : Profiles c.admissibleDomain := ⟨
  f c,
  U c,
  fun _ hp ↦ (f_smoothAt c hsep hp.1 hp.2).contDiffWithinAt,
  fun _ hp ↦ (U_smoothAt c hp.1 hp.2).contDiffWithinAt,
  F.axisDatum,
  fun _ _ ↦ F.axisDatum_contDiff.contDiffAt⟩
theorem profiles_E (hX : 0 < p.1) :
    (profiles c hsep).E p = E c p := (E_eq_sqrt_mul_f c hsep hX).symm
theorem physical_density_eq (hx : 0 < x) eta :
    density (fun t ↦ U c (t, eta)) (fun t ↦ E c (t, eta)) x =
      regularDensity (profiles c hsep) (x, eta) := by
  have h := regularDensity_eq (profiles c hsep) hx eta
  simp [profiles_E c hsep, hx] at h ⊢
  exact h
end
def heatJoin := radius c * matchFraction
def heatBlend X := radialSwitch c.heatJoin 1 X
theorem heatJoin_pos : 0 < heatJoin c := mul_pos c.radius_pos matchFraction_pos
theorem heatJoin_lt_radius : heatJoin c < radius c :=
  mul_lt_of_lt_one_right c.radius_pos matchFraction_lt_one
def heatedE p :=
  E c p + heatBlend c p.1 * (HeatedOutgoing.E F c.radius coef p - E c p)
theorem heatedE_before {p} (hp : p.1 ≤ heatJoin c) :
    heatedE c coef p = E c p := by
  unfold heatedE heatBlend
  simp_all [radialSwitch_zero c.heatJoin_pos one_pos]
theorem heated_fields_after (p) (hp : heatJoin c < p.1) :
    U c p = HeatedOutgoing.U F c.radius p ∧ heatedE c coef p = HeatedOutgoing.E F c.radius coef p := by
  choose h1 h2 using physical_after_match c hp
  use h1
  unfold heatedE heatBlend
  by_cases hR : p.1 ≤ radius c
  simp [E_before_patch _ _ _ _ _ c.radius_pos (lt_trans c.heatJoin_pos hp) $ le_trans hR $ le_mul_of_one_le_right c.radius_nonneg $ one_le_exp $ by linarith [F.core.holdStart_pos, patchClock_after_hold F], h2]
  have h := lt_trans c.radius_pos $ lt_of_not_ge hR
  rw [radialSwitch_eq c.heatJoin_pos one_pos h, sigma_one]
  ring
  unfold heatJoin matchFraction
  simp [log_div, log_mul, ne_of_gt h, ne_of_gt c.radius_pos]
  linarith [log_le_log c.radius_pos $ le_of_not_ge hR]
section
variable {eta} (hetaq : eta ∈ parameterDomain) (hs : SmallDebt F c.debt eta)
include hsep hetaq hs
theorem heated_moments_at_match :
    moments c.U (heatedE c w.coefficients) c.heatJoin eta =
      moments (HeatedOutgoing.U F c.radius) (HeatedOutgoing.E F c.radius w.coefficients) c.heatJoin eta := by
  ext i
  apply (setIntegral_congr_fun measurableSet_Ioc _).trans $ (congrFun (physical_moments c hsep (physical_band_in_parameterInterval hetaq) hs le_rfl) i).trans $ setIntegral_congr_fun measurableSet_Ioc _
  all_goals
    intro x ⟨h0, h1⟩
    simp [heatedE_before c _ (p := (x, eta)) h1, E_before_patch _ _ _ _ _ c.radius_pos h0 $ le_trans h1 $ le_trans c.heatJoin_lt_radius.le $ le_mul_of_one_le_right c.radius_nonneg $ one_le_exp $ by linarith [F.core.holdStart_pos, patchClock_after_hold F], HeatedOutgoing.U]
theorem heated_density_integrable_at_match i :
    IntegrableOn (fun x ↦ density (fun t ↦ U c (t, eta))
      (fun t ↦ heatedE c w.coefficients (t, eta)) x i) $ Ioc 0 c.heatJoin :=
  congr_fun (regularDensity_integrable (profiles c hsep) (admissible_nonnegative c _ c.heatJoin_pos.le (physical_band_in_parameterInterval hetaq) hs) i) (fun x hx ↦ by simp [← physical_density_eq _ _ hx.1, heatedE_before c _, hx.2]) measurableSet_Ioc
end
def seedProfiles :=
  physicalProfiles (κ := kappa c)
    c.activationTime_pos c.before_big c.axialWidth_pos c.angularWidth_pos
section
variable (p : Point)
def extendedf :=
  if p.1 ≤ Xi then f c p else heatedE c coef p / sqrt (2 * p.1)
def extendedPi :=
  F.axisDatum p.2 + primitive (extendedf c coef · ^ 2) p
def extendedDomain : RadialDomain := ⟨
  {p | p ∈ c.admissibleDomain.carrier ∧ p.2 ∈ openBand},
  c.admissibleDomain.isOpen.inter $ isOpen_Ioo.preimage continuous_snd,
  fun p hp t ht ↦ ⟨RadialDomain.scale_mem _ p hp.1 t ht, hp.2⟩⟩
variable {p : Point}
include hsep
theorem Xi_lt_heatJoin : Xi < heatJoin c :=
  lt_of_le_of_lt (shape_clock_after_Xi c hsep)
    $ mul_lt_mul_of_pos_left (exp_strictMono $ by norm_num) c.radius_pos
theorem extendedE_eq_sqrt_f (hX : 0 < p.1) :
    heatedE c coef p = sqrt (2 * p.1) * extendedf c coef p := by
  unfold extendedf
  split_ifs with hp
  exact heatedE_before c coef (le_trans hp (Xi_lt_heatJoin c hsep).le) ▸ E_eq_sqrt_mul_f c hsep hX
  field_simp
open OutgoingDilation HeatProfileExtension HeatTailEdit ParametricHeatTail in
theorem extendedf_smoothAt (hp : p ∈ c.extendedDomain.carrier) :
    SmAt (extendedf c w.coefficients) p := by
  rcases hp with ⟨⟨h1, h2⟩, h3, h4⟩
  apply split_smoothAt (f_smoothAt c hsep h1 h2) _ $ extendedE_eq_sqrt_f c _ hsep
  intro hX
  have := radius_pos c
  have := extension_contDiff $ lt_add_of_pos_right 1 F.h_pos
  have := w.smooth.contDiffAt $ Icc_mem_nhds (by linarith) h4
  have := shapedPatchAmplitude_contDiff F
  have := radialSwitch_contDiff c.heatJoin_pos one_pos
  have := E_smoothAt c hsep hX h1.2 h2
  unfold SmAt heatedE heatBlend HeatedOutgoing.E heatE patchIncrement multiplier switch scaledProfile correction OutgoingDilation.E Profile.E diffusion switchRadius OutgoingDilation.radius at *
  fun_prop (disch := positivity)
def extendedProfiles : Profiles c.extendedDomain := ⟨
  extendedf c w.coefficients,
  U c,
  fun _ hp ↦ (extendedf_smoothAt c w hsep hp).contDiffWithinAt,
  fun _ hp ↦ (U_smoothAt c hp.1.1 hp.1.2).contDiffWithinAt,
  F.axisDatum,
  fun _ _ ↦ F.axisDatum_contDiff.contDiffAt⟩
theorem extended_seed_fields (hp : p.1 ≤ Xi) :
    extendedf c coef p = c.seedProfiles.f p ∧ U c p = c.seedProfiles.U p :=
  ⟨(ite_eq_left hp).trans $ ite_eq_left hp, (physical_before_Xi c hsep hp).1⟩
end
end Controls
structure Witness where
  axis : AxisStage F
  controls : Controls axis
  outgoing_specification : Specification F
  heatBound : ℝ
  heat : CompensationWitness F controls.radius heatBound
  separated : controls.separation ≤ exp (-8)
  debt_small : ∀ eta ∈ parameterDomain, SmallDebt F controls.debt eta
namespace Witness
variable {F : Profile} (W : Witness F) {p : Point}
open Controls CompensationWitness
protected abbrev radius := W.controls.radius
protected abbrev radius_pos := W.controls.radius_pos
protected abbrev norm := W.axis.normalization
protected abbrev heatCoeff := W.heat.coefficients
protected abbrev kappa := W.controls.kappa
protected abbrev activationTime := W.controls.activationTime
protected abbrev activationTime_pos := W.controls.activationTime_pos
protected abbrev referenceWidth := W.controls.referenceWidth
protected abbrev referenceWidth_pos := W.controls.referenceWidth_pos
protected abbrev referenceWidth_small := W.controls.referenceWidth_small
protected abbrev referenceInput := W.axis.referenceInput
protected abbrev scale := W.axis.scale
protected abbrev scale_pos := W.axis.scale_pos
def f := W.controls.extendedf W.heatCoeff
def U := W.controls.U
def E := W.controls.heatedE W.heatCoeff
def Pi := W.controls.extendedPi W.heatCoeff
def domain := W.controls.extendedDomain
def profiles : Profiles W.domain :=
  extendedProfiles W.controls W.heat W.separated
theorem domain_contains (hX : 0 ≤ p.1) (hetaq : p.2 ∈ parameterDomain) :
    p ∈ W.domain.carrier := ⟨admissible_nonnegative _ _ hX
  (physical_band_in_parameterInterval hetaq) $ debt_small W _ hetaq, Icc_subset_Ioo (by norm_num) (by norm_num) hetaq⟩
section
variable (hX : 0 < p.1)
include hX
theorem E_eq_sqrt_f : E W p = sqrt (2 * p.1) * f W p :=
  extendedE_eq_sqrt_f _ _ W.separated hX
theorem E_positive (hetaq : p.2 ∈ parameterDomain) :
    0 < E W p := by
  unfold E
  by_cases hp : p.1 ≤ heatJoin W.controls
  exact heatedE_before _ _ hp ▸ Controls.E_positive _ W.separated hX (physical_band_in_parameterInterval hetaq) $ debt_small W _ hetaq
  exact (heated_fields_after _ _ _ $ lt_of_not_ge hp).2 ▸ positive _ p.2 p.1 hetaq hX
end
def replace (hetaq : eta ∈ parameterDomain) i b hgb :=
  global_integral_replace_renormalized b (heated_density_integrable_at_match _ W.heat W.separated hetaq (debt_small W eta hetaq) i) (heated_outgoing_density_integrable _ hetaq _ i) hgb (congrFun (heated_moments_at_match _ _ W.separated hetaq $ debt_small W eta hetaq) i) fun x hx ↦ by simp_all [heated_fields_after _ W.heatCoeff]
theorem five_moments (hetaq : eta ∈ parameterDomain) :
    FiveMomentCertificate W.U W.E (powerH F W.radius) (F.axisDatum eta) eta :=
  ⟨(replace W hetaq 1 _ $ renormalized_integrable _ eta hetaq).2.trans $ renormalized_zero _ eta hetaq⟩
theorem pressure_canonical (hX : 0 ≤ X) (hetaq : eta ∈ parameterDomain) :
    Pi W (X, eta) = -(1 / 2) * ∫ x in Ioi X, E W (x, eta) ^ 2 / x := by
  have h := replace W hetaq 4 0 $ congr_fun ((canonicalKernel_integrable _ eta hetaq).div_const 2) (fun x _ ↦ by simp; ring) measurableSet_Ioi
  simp at h
  have := integral_Ioi_sub_Ioi h.1 hX
  rw [integral_of_le hX, setIntegral_congr_fun measurableSet_Ioc (g := fun x ↦ f W (x, eta) ^ 2) fun x hx ↦ ?_, h.2] at this
  unfold Pi extendedPi primitive E
  simp [← axisDatum_eq W.heat eta hetaq, axisDatum, integral_of_le hX]
  erw [← this]
  simp [div_mul_eq_div_div_swap, integral_div]
  ring
  rw [← E, E_eq_sqrt_f W hx.1, mul_pow, sq_sqrt]
  all_goals grind
theorem heat_agreement (hX : heatJoin W.controls < p.1)
    (hetaq : p.2 ∈ parameterDomain) :
    U W p = HeatedOutgoing.U F W.radius p ∧
    E W p = HeatedOutgoing.E F W.radius W.heatCoeff p ∧
    Pi W p = HeatedOutgoing.Pi F W.radius W.heatCoeff p :=
  (heated_fields_after _ _ _ hX).imp_right (⟨·, (pressure_canonical W (lt_trans (heatJoin_pos _) hX).le hetaq).trans $ congrArg _ $ setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [E, (heated_fields_after _ _ (x, p.2) $ lt_trans hX hx).2]⟩)
theorem after_pulse_open (hr : heatJoin W.controls < r)
    (hp : (r, eta) ∈ W.domain.carrier)
    (hfar : pulseEndRadius F W.radius ≤ r) :
    U W (r, eta) = 0 ∧ (∫ x in Ioc 0 r, U W (x, eta)) = 0 :=
  have ho := after_pulse _ _ eta _ W.radius_pos
    (lt_trans (heatJoin_pos _) hr) hfar
  ⟨(physical_after_match _ (p := (r, eta)) hr).1.trans ho.1, (congrFun (physical_moments _ W.separated hp.1.1.2 hp.1.2 hr.le) 0).trans ho.2⟩
theorem E_extended_after_radius (hp : W.radius < p.1) :
    E W p = HeatedOutgoing.E F W.radius W.heatCoeff p :=
  (heated_fields_after _ _ _ $ (heatJoin_lt_radius _).trans hp).2
end Witness
end NominalProfile
-- === NavierStokes.MatchingDebtBounds ===
-- === NavierStokes.ParametricRadialExtension ===
namespace ParametricRadialExtension
open Metric EvenRadialDescent SpacetimeGluing
variable {S} {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : Plane → E} (hg : SmOn g $ Ici 0 ×ˢ univ)
namespace ParameterWindow
variable (w : ParameterWindow S) (eta)
theorem parameterMap_mem : parameterMap w eta ∈ S :=
  outer_subset w $ abs_lt.mp $ by
    simpa [parameterMap, bump] using bump_retract w.bump eta
end ParameterWindow
open ParameterWindow
def extension (w : ParameterWindow S) (F : Plane → E)
    (hF : SmOn F $ univ ×ˢ S)
    (he : ∀ eta ∈ S, ∀ r, F (-r, eta) = F (r, eta)) (p : Plane) :=
  let G (q : Plane) := F (q.1, parameterMap w q.2)
  have hG : Sm G := hF.comp_contDiff
    (contDiff_fst.prodMk $ w.parameterMap_contDiff.comp contDiff_snd)
    fun q ↦ ⟨trivial, parameterMap_mem w q.2⟩
  bump w p.2 • halfPlaneExtension
    ((descend_smoothOn hG (he _ $ parameterMap_mem w ·)).comp
      ((contDiff_const (c := 2)).mul contDiff_fst |>.prodMk contDiff_snd).contDiffOn
      fun q hq ↦ ⟨by simpa using hq.1, trivial⟩) p
end ParametricRadialExtension
namespace MatchingDebtBounds
open NominalProfile OutgoingSchedule ShapeTransition ParametricRadialExtension

abbrev Field := Point → ℝ
def specWindow := parameterWindow parameterInterval_open original_interval_interior
abbrev parameterClamp := specWindow.parameterMap
theorem parameterClamp_eventuallyEq (heta : eta ∈ uIcc1) :
    GermEq eta parameterClamp id :=
  (continuous_abs.continuousAt.eventually_lt continuousAt_const $ lt_of_le_of_lt (abs_le.2 heta) specWindow.one_lt_inner).mono fun _ hx ↦ specWindow.parameterMap_eq hx.le
def extendField scale (f : Field) (p : Point) :=
  f (p.1 * sigma (scale * p.1 + 2), parameterClamp p.2)
theorem extendField_smooth {N : Input} (hf : SmOn f N.radialDomain.carrier) : Sm $ extendField N.scale f :=
  hf.comp_contDiff (by
    have : Sm parameterClamp := specWindow.parameterMap_contDiff
    fun_prop) fun p ↦ ⟨by
    set y := N.scale * p.1 + 2
    by_cases h : y ≤ 0
    simp_all [sigma_zero]
    nlinarith [sigma_le_one y, sigma_nonneg y], specWindow.parameterMap_mem _⟩
variable {F} {A : AxisStage F} (c : Controls A) (p : R2)
abbrev extendedU :=
  extendField A.scale c.seedU (c.radius * p.1, p.2)
abbrev extendedF :=
  shapeField Xi c.shapeTime
    (c.initialShape ∘ parameterClamp) (extendField A.scale c.seedF) (c.radius * p.1, p.2)
def SmallControl N eps :=
  c.reference.SmallLogControl uIcc1 N eps
    c.activationTime c.kappa c.axialWidth c.angularWidth
structure MatchingBounds N rho : Prop where
  separation : c.separation < exp (-8)
  normalized_jets : ∀ n ≤ N, ∀ eta ∈ uIcc1,
    ‖jDeriv n (normalizedDebt F c.debt) eta‖ < rho
  shape_slope : ∀ y, ∀ eta ∈ uIcc1,
    11 / 20 ≤ 1 / 2 + deriv (fun s ↦ logProfile A.normalization c.shapeTime
      c.initialShape (s, eta)) y ∧
    1 / 2 + deriv (fun s ↦ logProfile A.normalization c.shapeTime
      c.initialShape (s, eta)) y ≤ 13 / 20
variable {c}
theorem SmallControl.mono {N eps eps'}
    (hc : SmallControl c N eps) (he : eps ≤ eps') : SmallControl c N eps' := by
  cases hc
  constructor
  all_goals grind
theorem SmallControl.of_le {N M eps}
    (hc : SmallControl c M eps) (hNM : N ≤ M) : SmallControl c N eps := by
  cases hc
  constructor
  all_goals grind
theorem MatchingBounds.smallDebt {N rho} (hb : MatchingBounds c N rho)
    (hr : rho ≤ resetSolver.radius) {eta} (heta : eta ∈ uIcc1) :
    SmallDebt F c.debt eta :=
  lt_of_lt_of_le (by simpa using normalized_jets hb 0 zero_le eta heta) hr
end MatchingDebtBounds
-- === NavierStokes.MatchingConeBounds ===
namespace MatchingConeBounds
open ProfileHistories ActivationContinuation AxisReference Classical NaturalProfile OutgoingEntranceCone ReferenceBounds ShapeTransition FiveProfileMoments StockReference Metric SchedulePressure JetBounds StressAlgebra intervalIntegral
open MatchingDebtBounds NominalProfile
open Controls hiding U
open OutgoingSchedule hiding angular
abbrev ShapeParameter B :=
  uIcc1 × uIcc1 × Icc (11 / 20 : ℝ) 1 × BoundedJets B
theorem actual_shape_source_threshold {h j sigma B}
    (hs : SmallParameters h j) (hsigma : 0 < sigma) (hB : 1 ≤ B) :
    ∃ M, 0 < M ∧ ∀ Λ, M ≤ Λ →
      ∀ {D} (P : Profiles D) (p : Point) theta ell g,
      p.2 ∈ Icc (-1) 1 → theta ∈ Icc 0 1 → ell ∈ Icc (11 / 20) (13 / 20) →
      logSlope P p = ell →
      parameterPartial P.f p / P.f p =
        (1 - theta) * (Λ * realGradient h j sigma p.2 + g) -
          theta * shapeGradient p.2 →
      |Λ * (P.U p - U j p.2)| ≤ B → |Λ * (P.Ubar p - U j p.2)| ≤ B →
      |Λ * (average (parameterPartial P.U) p - 4)| ≤ B → abs g ≤ B →
      5 / 4 < sourceQ P h p := by
  have ⟨h0, h1, j0, j1⟩ := hs
  let sR eta theta ell (v : Fin 5 → ℝ) t :=
    let Hc := H h j eta + t * d eta * v 1
    (t * (2 * D h * eta * v 2 + d eta * v 3) - W h j eta) * ell - h * (1 - 2 * eta * (U j eta + t * v 1)) + theta * Hc * shapeGradient eta -
      (1 - theta) * (Hc * v 4 + d eta * v 1 * realGradient h j sigma eta)
  have shapeModel_continuous :
      Continuous fun p : ShapeParameter B × ℝ ↦ sR p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 := by
    have hv i : Continuous fun p : ShapeParameter B × ℝ ↦ p.1.2.2.2.val i :=
      (continuous_apply i).comp $ by fun_prop
    have := realGradient_continuous h j hsigma
    dsimp [sR, W, H, U, d, shapeGradient]
    fun_prop (disch :=
      intro
      positivity)
  choose M0 hM0 hmain using compact_absorption (fun p : ShapeParameter B ↦ (1 - p.2.1) * L h p.1 * chi h j sigma p.1) _ (by
      have := chi_continuous h j hsigma
      unfold L
      fun_prop) (by
      simpa only [comp_def] using shapeModel_continuous.comp $ .prodMk_left 0)
    (fun p ↦ mul_nonneg (mul_nonneg (sub_nonneg_of_le p.2.1.property.2)
      (L_pos hs p.1.property).le) (chi_bounds _ _ hsigma _).1)
    (3 / 2) $ by
        intro p hz
        have hetaq := p.1.property
        have ⟨e0, e1⟩ := hetaq
        simp [ne_of_gt $ L_pos hs hetaq] at hz
        have := d_nonneg hetaq
        have : -1 / 500 ≤ H h j p.1 * shapeGradient p.1 := by
          unfold H U D d shapeGradient at *
          rw [mul_div_assoc', le_div_iff₀ $ by positivity]
          nlinarith [mul_nonneg j0.le this]
        have : 1 - 2 * p.1 * U j p.1 ≤ 10 := by
          unfold U
          nlinarith
        cases hz
        all_goals
          simp_all [sR, chi_zero_imp_H_zero h j hsigma, gradient_zero_of_chi_zero h j hsigma]
          nlinarith [neg_W_lower_bound hs p.1.2, p.2.2.1.2.1]
  choose tau htau hpert using compact_small_perturbation _ shapeModel_continuous $ one_div_pos.2 four_pos
  use M0 + tau⁻¹, by positivity
  intro Λ hLam _ P p theta ell g hetaq ht hl hle hg hu hv hveta hgb
  have := inv_pos.2 htau
  have hLamp : 0 < Λ := by linarith
  let v := ![1, Λ * (P.U p - U j p.2), Λ * (P.Ubar p - U j p.2), Λ * (average (parameterPartial P.U) p - 4), g]
  let q : ShapeParameter B := (⟨p.2, hetaq⟩, ⟨theta, by grind⟩, ⟨ell, by grind⟩, ⟨v, by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg $ by linarith]
      clear hpert hmain
      simp_all [Fin.forall_fin_succ, v]⟩)
  linarith [neg_lt_of_abs_lt $ hpert q Λ⁻¹ $ by simpa [abs_of_pos hLamp] using inv_lt_of_inv_lt₀ htau $ by linarith, hmain Λ (by linarith) q, show sourceQ P h p =
      Λ * ((1 - theta) * L h p.2 * chi h j sigma p.2) +
        sR p.2 theta ell v Λ⁻¹ by
      have := ne_of_gt hLamp
      have hid := gradient_identity h j sigma p.2
      simp +zetaDelta [sourceQ, H, W, Profiles.W, D, d, axialExponent, coordinateFactor] at hid ⊢
      grind]
variable {delta} {F} {j} {A : AxisStage F} (hj : SmallParameters F.h j) (prep : AxisPreparation F j)
def shapeConstant :=
  1 + jetConstant prep.inputs.coefficients 0 0 +
    9 * jetConstant prep.inputs.coefficients 0 1
theorem shapeConstant_one : 1 ≤ shapeConstant prep := by grind [shapeConstant, jetConstant_nonneg]
def shapeScale :=
  max 1 $ max
    (stabilityScale prep.inputs.epsilon
      $ profileErrorConstant prep.inputs)
    $ choose $ actual_shape_source_threshold hj prep.sigma_pos $ shapeConstant_one prep
structure PreparedBounds
    (c : Controls A) N rho delta radiusFloor : Prop where
  matching : MatchingBounds c N rho
  debt_radius : rho ≤ resetSolver.radius
  scale_large : shapeScale A.small A.preparation ≤ A.scale
  control : SmallControl c 1 $ 1 ⊓ 1 / A.scale
  radius_large : radiusFloor ≤ radius c
  coefficients : FiniteJetBound N (resetCoefficients F c.debt)
    uIcc1 delta
  endpoint : ∀ eta ∈ uIcc1, ∀ n ≤ N,
    |iteratedDeriv n (fun e ↦ initialAxial c e - 4 * e) eta| ≤ delta
theorem PreparedBounds.shape_relaxed
    {c : Controls A} {N rho radiusFloor}
    (hb : PreparedBounds c N rho delta radiusFloor) {X eta}
    (hX : Xi ≤ X) (hR : X ≤ radius c * exp (-8))
    (hetaq : eta ∈ uIcc1)
    (hinit : 2 < p1 (profiles c hb.matching.separation.le)
      F.h (Xi, eta)) :
    IsRelaxed (profiles c hb.matching.separation.le) F.h (X, eta) := by
  have := Xi_pos
  have hS := A.scale_pos
  have hetaJ := original_interval_interior hetaq
  have hN := parameterInterval_open.mem_nhds hetaJ
  have hm := matching hb
  set P := profiles c hm.separation.le
  have hsmall := hm.smallDebt hb.debt_radius hetaq
  have hXR := lt_of_le_of_lt (shape_clock_after_Xi c le_rfl) $ mul_lt_mul_of_pos_left hm.separation $ radius_pos c
  have hpsv {Y e} h1 h2 he : P.f (Y, e) = _ := (mul_left_cancel₀ (sqrt_pos.2 $ by linarith).ne' $ (E_eq_sqrt_mul_f c hm.separation.le $ by linarith).symm.trans (before_restore c h2).2).trans (seed_held c h1 he).1
  have hspos s (hs : s ∈ Icc Xi X) := lt_of_lt_of_le Xi_pos hs.1
  have hmem s hs := admissible_nonnegative c (s, eta) (hspos s hs).le hetaJ hsmall
  have hl s (hs : s ∈ Icc Xi X) : logSlope P (s, eta) ∈ Icc (11 / 20) (13 / 20) := by
    have := hspos s hs
    convert mem_Icc.2 (hm.shape_slope (log $ s / Xi) eta hetaq) using 1
    unfold logSlope
    rw [(uniqueDiffOn_Icc hXR _ $ Icc_subset_Icc_right hR hs).eq_deriv _ (radialPartial_hasDerivAt P.f_smooth $ hmem s hs).hasDerivWithinAt $ (((logProfile_hasDerivAt _ _ eta).differentiableAt.hasDerivAt.comp s $ ((hasDerivAt_id' s).div_const Xi).log $ by positivity).exp.div ((hasDerivAt_const_mul 2).sqrt $ by positivity) $ by positivity).hasDerivWithinAt.congr_of_mem (fun y hy ↦ hpsv hy.1 hy.2 hetaJ) $ Icc_subset_Icc_right hR hs, hpsv hs.1 (le_trans hs.2 hR) hetaJ]
    dsimp [angular]
    field_simp
    rw [sq_sqrt $ by positivity]
    ring
  let cf := A.preparation.inputs.coefficients
  have := jetConstant_nonneg cf 0 0
  have := jetConstant_nonneg cf 0 1
  have hA := ((slice_smooth (y := finalTime c.reference) $ logAmplitude_smooth c.reference parameterInterval_open c.activationTime c.kappa c.axialWidth c.angularWidth).contDiffAt hN).diffAt.hasDerivAt
  have herr := hb.control.positive_log_jets _ ⟨reference_before_big c, le_rfl⟩ eta hetaq 1 le_rfl one_pos
  rw [iteratedDeriv_one, (hA.fun_sub $ funext (initialLog_natural A.small) ▸ (parameter_deriv $ A.referenceInput.f_smooth.contDiffAt_open (domain_isOpen _) $ endpoint_mem _ hetaq).log (A.referenceInput.endpoint_f_pos hetaJ).ne').deriv] at herr
  have hf s (hs : s ∈ Icc Xi X) : 0 < P.f (s, eta) := by
    rw [hpsv hs.1 (le_trans hs.2 hR) hetaJ]
    have := hspos s hs
    unfold angular
    positivity
  have hL := L_pos A.small hetaq
  have hXX := right_mem_Icc.2 hX
  have hp : 2 < p1 P F.h (X, eta) := by
    have hHpos s hs : 0 < P.H _ := mul_pos (mul_pos two_pos $ hspos s hs) $ hf s hs
    have hd s hs := (primitive_hasDerivAt  (P.angularSource_smooth F.h) $ hmem s hs).sub $ (radialPartial_hasDerivAt  P.H_smooth $ hmem s hs).const_mul $ 2 * L F.h eta
    dsimp only at hd
    have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc Xi X) (HasDerivAt.continuousOn hd) (fun s hs ↦ (hd s $ interior_subset hs).hasDerivWithinAt) ?_ (left_mem_Icc.2 hX) hXX hX
    rw [p1_primitive P $ ne_of_gt $ hspos X hXX, lt_div_iff₀ $ mul_pos hL $ hHpos X hXX]
    rw [p1_primitive P Xi_pos.ne', lt_div_iff₀ $ mul_pos hL $ hHpos Xi $ left_mem_Icc.2 hX] at hinit
    simp at this
    linarith
    intro s hs
    replace hs := interior_subset hs
    have hY := le_of_lt $ hspos s hs
    have hR := le_trans hs.2 hR
    have hseed t (ht : t ∈ Icc 0 1) n (hn : n ≤ 1) : |A.scale * iteratedDeriv n (fun e ↦ P.U (t * s, e) - U A.j e) eta| ≤ jetConstant cf 0 n + 1 := by
      simp only [P, Controls.profiles, fun e ↦ (before_restore c (p := (t * s, e)) $ le_trans (mul_le_of_le_one_left hY ht.2) hR).1]
      have hX := mul_nonneg ht.1 hY
      generalize t * s = X at *
      by_cases hx : X ≤ radius0 c.reference
      have := (le_div_iff₀ hS).mp hx
      simp only [fun e ↦ seed_initial c (p := (X, e)) hx]
      rw [naturalU_error_jet _ _ (by
        constructor
        all_goals nlinarith) hetaJ n]
      field_simp
      exact le_add_of_le_of_nonneg (coefficient_jet_bound A.natural.profile.norm_ball 0 n $ by
        rw [abs_of_nonneg $ by positivity]
        nlinarith).2 zero_le_one
      rw [abs_mul, abs_of_pos hS, ← le_div_iff₀' hS, add_div]
      simp only [seedU, physicalU, logPoint, hx]
      apply jet_transfer (((slice_smooth $ axialVelocity_smooth _ parameterInterval_open).contDiffAt hN).sub (uStar_smooth _).contDiffAt) ((c.reference.initialU_smooth.contDiffAt hN).sub (uStar_smooth _).contDiffAt) _ $ initialU_error_jet_bound A.small n hetaJ
      simp only [sub_sub_sub_cancel_right]
      have key t ht := le_of_lt $ lt_of_lt_of_le (hb.control.axial_jets t ht eta hetaq n hn) inf_le_right
      by_cases hf : logTime c.reference X ≤ finalTime c.reference
      exact key _ ⟨log_nonneg $ (one_le_div c.reference.radius0_pos).mpr $ le_of_not_ge hx, hf⟩
      rw [EventuallyEq.iteratedDeriv_eq n]
      exact key _ ⟨reference_before_big c, le_rfl⟩
      filter_upwards [hN] with e he
      exact congrArg (· - _) $ axialField_hold c.axialWidth_pos _ (axialStock_smooth _ parameterInterval_open) (by linarith [hb.control.finish_before, angularWidth_pos c]) (le_of_not_ge hf) he
    have hp := hmem s hs
    have : 2 ≤ s := le_trans (by norm_num [Xi]) hs.1
    have := (choose_spec $ actual_shape_source_threshold A.small A.preparation.sigma_pos $ shapeConstant_one _).2 _ (le_of_max_le_right $ le_of_max_le_right hb.scale_large) P _ (sigma $ log (s / Xi) / shapeTime c) _ _ hetaq ⟨sigma_nonneg _, sigma_le_one _⟩ (hl s hs) rfl ?_ ?_ ?_ ?_ $ le_trans (le_trans (abs_sub_le ..) $ add_le_add (herr.le.trans inf_le_left) $ natural_log_bound _ A.preparation.sigma_pos A.normalization_pos (le_of_max_le_left $ le_of_max_le_right hb.scale_large) $ by
      rw [AxisStage.referenceInput, endpoint_rescale]
      constructor
      norm_num
      exact hetaq) ?_
    have : s * radialPartial P.H (s, eta) = P.H (s, eta) * logSlope P (s, eta) := by
      rw [H_radialPartial P hp]
      unfold Profiles.H logSlope
      grind
    rw [angularSource_eq P hp $ ne_of_gt $ hf s hs]
    nlinarith [hHpos s hs, show 0 ≤ s * sourceQ P _ _ - 2 * L _ eta * logSlope P _ by nlinarith [(hl s hs).2, L_le_one A.small eta]]
    have := shape_pos eta
    rw [(parameterPartial_hasDerivAt P.f_smooth hp).unique $ (((((hA.const_add _).const_mul $ 1 - sigma (log _ / _)).fun_add $ ((shape_hasDerivAt eta).log this.ne').const_mul $ sigma $ log _ / _).const_add $ -log _ + log _ / 10).exp.div_const _).congr_of_eventuallyEq $ eventually_of_mem hN fun _ ↦ hpsv hs.1 hR, hpsv hs.1 hR hetaJ]
    dsimp [angular, logProfile, blend, initialShape, endpointLog, logShape]
    field_simp
    ring
    all_goals unfold shapeConstant
    exact le_trans (by simpa using hseed 1 ⟨zero_le_one, le_rfl⟩ 0 zero_le) $ by linarith
    exact le_trans (average_error_bound P.U_smooth hp fun t ht ↦ by simpa using hseed t ht 0 zero_le) $ by linarith
    linarith [average_error_bound (parameterPartial_smooth P.U_smooth) hp fun t ht ↦ by
        simpa [((parameterPartial_hasDerivAt P.U_smooth $ admissible_nonnegative c (t * s, eta) (mul_nonneg ht.1 hY) hetaJ hsmall).fun_sub $ uStar_hasDerivAt _ eta).deriv] using hseed t ht 1 le_rfl]
    linarith
  simpa [IsRelaxed, shearB, (uniqueDiffOn_Icc hXR _ ⟨hX, hR⟩).eq_deriv _ (radialPartial_hasDerivAt P.U_smooth $ hmem X hXX).hasDerivWithinAt $ (hasDerivWithinAt_const ..).congr_of_mem (fun s hs ↦ (before_restore c _).1.trans $ (seed_held c hs.1 hetaJ).2) ⟨hX, hR⟩] using zero_axial_relaxed (by grind [logSlope_eq_shear]) (by grind [logSlope_eq_shear]) hp
structure PreparedWitness F N delta radiusFloor where
  axis : AxisStage F
  order : ℕ
  tolerance : ℝ
  continuation : ContinuationWitness axis.natural axis.scale_pos
    axis.small F.axisDatum_contDiff order tolerance
  shapeTime : ℝ
  shapeTime_pos : 0 < shapeTime
  rho : ℝ
  bounds : PreparedBounds
    (ofContinuation axis continuation shapeTime shapeTime_pos)
    N rho delta radiusFloor
theorem preparedWitness_exists F (hP : 2 ≤ F.P)
    (hh : F.h ≤ 1 / 1000) N (hN : 1 ≤ N)
    (hdelta : 0 < delta) radiusFloor :
    Nonempty (PreparedWitness F N delta radiusFloor) := by
  have hr0 := resetSolver.radius_pos
  have hb0 := resetSolver.bound_pos
  have hI := idealAmplitude_smooth F
  choose Bs hBs hgb using smooth_solver_jet_bound hr0 resetSolver.smooth N
  let tau := 1 ⊓ resetSolver.radius / 2 ⊓ delta / (resetSolver.bound + N.factorial * Bs)
  have ht0 : 0 ≤ tau := by positivity
  let rho := tau ^ N
  have hrho : 0 < rho := by positivity
  choose Kn hKn hnorm using compact_normalizedDebt_jets
    uIcc1 isCompact_Icc hI idealU_smooth (ne_of_gt $ idealAmplitude_pos F ·) N
  choose KA e2 hA using spec_cs parameterInterval_open original_interval_interior hI.contDiffOn N
  choose BJ1 _ hJ using spec_cs parameterInterval_open original_interval_interior logShape_contDiff.contDiffOn N
  choose db hdb hm using ((by
    unfold restorationBound
    fun_prop : Continuous (Kn * restorationBound N KA ·)).tendsto 0).eventually_lt_const (show _ < rho / 4 by
    simp [restorationBound]
    positivity) |>.exists_gt
  let b := min db delta
  let j := b / 6 ⊓ 1 / 2000
  have hjpos : 0 < j := by positivity
  have hj := SmallParameters.mk F.h_pos hh hjpos $ min_le_of_right_le $ by norm_num
  choose dl sg hdl hsg hcut hin using F.axisDatum_eq.trans (axisPressure_eq _) ▸ ideal_prefix_analytic_inputs (NaturalAxisRange.ofSmall hj) (admissible _) hP (fun _ ↦ clockWeight_ideal _) fun _ ↦ shapeExponent_ideal _
  rcases hin with ⟨inputs⟩
  let prep := AxisPreparation.mk dl sg hdl hsg inputs 1 one_pos
  choose D _ hDb using finite_majorant (jetConstant inputs.coefficients 0) N
  choose M hcontinue using exists_activation_continuation inputs hj hsg _ hdl hcut
  choose Λ hM hshape hD0 using ((eventually_ge_atTop M).and $ (eventually_ge_atTop $ shapeScale hj prep).and $ (tendsto_id.const_div_atTop D).eventually_lt_const $ div_pos (lt_min hdb hdelta) three_pos).exists
  dsimp at hD0
  have hL1 := le_of_max_le_left hshape
  have hLam := lt_of_lt_of_le one_pos hL1
  choose B hB K hK BJ0 hBJ0 hseed using ordered_seed_bounds inputs hLam hj hsg (le_of_max_le_left $ le_of_max_le_right hshape) _ N
  let BJ := max BJ0 BJ1
  have := le_trans hBJ0 $ le_max_left _ BJ1
  choose T hT hslopes using exists_duration BJ $ by positivity
  let Ke := N.factorial * exp (2 * BJ) * (2 * BJ) ^ N
  choose Ccont hcontinueC using hcontinue Λ hLam hM
  choose C hpreC hCl hCc hC1 hrad hsepC using (((eventually_all_finite $ finite_Iic N).2 fun n _ ↦ (vanishingDebtBound_tendsto n B (2 ^ N * K * Ke) (Xi * exp T) KA T F.P_pos).eventually_lt_const $ div_pos hrho $ mul_pos four_pos hKn).and $ (eventually_ge_atTop $ entranceNormalization inputs Λ dl).and $ (eventually_ge_atTop Ccont).and $ (eventually_ge_atTop 1).and $ ((((tendsto_pow_atTop $ Nat.succ_ne_zero 9).comp $ tendsto_id.atTop_mul_const F.P_pos).const_mul_atTop Xi_pos).eventually_gt_atTop radiusFloor).and $ (separation_tendsto T F.P_pos).eventually_lt_const $ exp_pos $ -8).exists
  choose E hE using hcontinueC C hCc
  let tolerance := min j $ min 1 $ 1 / Λ
  rcases hE N tolerance (by positivity) with ⟨w⟩
  let A := AxisStage.mk j hj prep Λ C hL1 hCl E
  let c := ofContinuation A w T hT
  have hrc {X} (hX : 0 ≤ X) : sigma (A.scale * X + 2) = 1 := sigma_one $ by nlinarith
  have hc : SmallControl c N tolerance := w.logarithmic_control
  choose hfa hfe using hseed (by positivity) _ c.before_big c.axialWidth_pos c.angularWidth_pos $ hc.mono $ min_le_of_right_le inf_le_left
  have hdrift : ∀ eta ∈ uIcc1, ∀ n ≤ N, |iteratedDeriv n (fun e ↦ initialAxial c e - 4 * e) eta| ≤ b := by
    intro eta heta n hn
    have hN := parameterInterval_open.mem_nhds $ original_interval_interior heta
    have hE := c.initialAxial_smooth.contDiffAt hN
    have hD := hE.sub (uStar_smooth j).contDiffAt
    apply le_trans (jet_transfer (ε := abs j) (by fun_prop) hD (by
        simp [U, iteratedDeriv_const]
        split_ifs
        all_goals simp) $ jet_transfer hD ((c.reference.initialU_smooth.contDiffAt hN).sub (uStar_smooth j).contDiffAt) (by simpa [Controls.initialAxial, endpointU] using le_of_lt $ (hc.mono inf_le_left).axial_jets _ ⟨reference_before_big c, le_rfl⟩ eta heta n hn) $ initialU_error_jet_bound hj n $ original_interval_interior heta)
    have : j ≤ b / 6 := inf_le_left
    linarith [abs_of_pos hjpos, div_le_div_of_nonneg_right (hDb n hn) hLam.le]
  have hsm : separation c ≤ matchFraction := le_trans hsepC.le $ exp_le_exp_of_le $ by norm_num
  have hUs : Sm $ extendedU c := (extendField_smooth c.seedU_smooth).comp $ by fun_prop
  have hAs := c.initialAxial_smooth.comp_contDiff specWindow.parameterMap_contDiff specWindow.parameterMap_mem
  have := logShape_contDiff
  have := radialSwitch_contDiff Xi_pos c.shapeTime_pos
  have h2 := c.initialShape_smooth.comp_contDiff specWindow.parameterMap_contDiff specWindow.parameterMap_mem
  have := extendField_smooth c.seedF_smooth
  have hFs : Sm $ extendedF c := by
    unfold Sm extendedF shapeField at *
    generalize c.initialShape ∘ parameterClamp = G at *
    fun_prop
  have hm : MatchingBounds c N rho := ⟨hsepC, fun n hn eta heta ↦ lt_of_eq_of_lt (congrArg norm ((?_ : GermEq eta _ _).iteratedFDeriv ℝ n).eq_of_nhds) $ lt_of_le_of_lt (hnorm _ (let ⟨h1, h2, h3⟩ := resetParts_smooth (R := radius c) c.separation_pos hsm hUs hFs hAs hI
    ((h1.sub h2).add h3).neg) (rho / (4 * Kn) + restorationBound N KA db) (by
      unfold restorationBound
      positivity) ?_ eta heta n hn) ?_, fun y eta heta ↦ hslopes _ _ y eta (le_max_of_le_left $ hfe eta heta 0 zero_le) $ le_max_of_le_right $ hJ eta heta 0 zero_le⟩
  rotate_left
  · filter_upwards [parameterClamp_eventuallyEq heta, parameterInterval_open.mem_nhds $ original_interval_interior heta] with e he heJ
    unfold NominalProfile.normalizedDebt
    congr 1
    have hr := le_of_lt c.separation_pos
    have h1 : moments c.bU c.bE c.separation e = rawVec c.radius c.separation (extendedU c) (extendedF c) e := by
      ext i
      simp [rawVec, integral_of_le hr]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      have hxc := le_trans hx.2 hsm
      have hX := mul_nonneg c.radius_nonneg hx.1.le
      have hU : bU c (x, e) = extendedU c (x, e) := by
        simp [baseU, splice, hxc, extendField, hrc hX, he, preparedU, restoredU, radialSwitch_zero (mul_pos (matchingRadius_pos F A.normalization_pos) $ exp_pos _) one_pos $ mul_le_mul_of_nonneg_left (le_trans hx.2 hsepC.le) c.radius_nonneg]
        rfl
      have hE : bE c (x, e) = sqrt (2 * x) * (sqrt c.radius * extendedF c (x, e)) := by
        simp [baseE, splice, hxc, shapeField, extendField, hrc hX, he]
        simp [preparedE, radius, shapeField, sqrt_mul' _ hx.1.le]
        ring
      fin_cases i
      all_goals
        simp [density, hE, mul_pow, sq_sqrt c.radius_nonneg]
        clear * - hU hx
        grind
    ext i
    have hU := base_density_integrable c (r := matchFraction) heJ i
    have hV := outgoing_density_integrable F e matchFraction i
    simp [Controls.debt, actualDebt, ← h1, ← outgoing_manuscript_rows F hr $ le_trans hsm matchFraction_lt_one.le, moments]
    rw [restoreVec, integral_of_le hsm, (setIntegral_congr_fun measurableSet_Ioc ?_).trans $ integral_sub (hU.mono_set $ Ioc_subset_Ioc_left hr) $ hV.mono_set $ Ioc_subset_Ioc_left hr, prefix_integral_split hr hsm hU, prefix_integral_split hr hsm hV]
    ring
    intro x hx
    have hx0 := lt_trans c.separation_pos hx.1
    have hx1 := le_trans hx.2 matchFraction_lt_one.le
    fin_cases i
    all_goals simp [density, base_restore_segment c hx.1.le hx.2 heJ, F.U_ideal, F.E_ideal, hx0, hx1, restore, he, idealE, idealAmplitude, restoreDefect, restoreDensityJ, restoreDensityS]
    all_goals ring
  intro eta heta n hn
  have hpc := parameterClamp_eventuallyEq heta
  apply le_trans (resetVector_jet_bound c.radius_nonneg c.separation_pos hsm matchFraction_lt_one.le (resetRadius_mul_separation $ by positivity) (by positivity) hC1 e2 hdb.le hUs hFs hAs hI n eta heta _ _ (hA eta heta · $ le_trans · hn) _) $ add_le_add (hpreC n hn).le _
  all_goals try
    intro x hx k hk
    have hx0 := mul_nonneg c.radius_nonneg hx.1.le
    have hsl f : GermEq eta (fun e ↦ extendField A.scale f (radius c * x, e)) fun e ↦ f (radius c * x, e) := by
      filter_upwards [hpc] with e he
      simp [extendField, hrc hx0, he]
  exact (hsl c.seedU).iteratedDeriv_eq k ▸ (hfa _ hx0 eta heta k $ le_trans hk hn).2
  have hg i (hi : i ≤ N) : |iteratedDeriv i (fun e ↦ radialSwitch Xi c.shapeTime (radius c * x) * (logShape e - (initialShape c ∘ parameterClamp) e)) eta| ≤ 2 * BJ := by
    erw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub (contDiffAt_infty.1 logShape_contDiff.contDiffAt i) $ contDiffAt_infty.1 h2.contDiffAt i, abs_mul, (hpc.fun_comp _).iteratedDeriv_eq i]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) $ by
      unfold radialSwitch
      split_ifs
      all_goals simp [abs_of_nonneg, sigma_nonneg, sigma_le_one]) $ le_trans (abs_sub _ _) $ two_mul BJ ▸ add_le_add (le_max_of_le_right $ hJ eta heta i hi) $ le_max_of_le_left $ hfe eta heta i hi
  apply le_trans $ product_jet_bound (by fun_prop) (B := Ke) (by fun_prop) (fun i hi ↦ (hsl _).iteratedDeriv_eq i ▸ (hfa _ hx0 eta heta i $ le_trans hi $ le_trans hk hn).1) fun i hi ↦ le_trans (comp_jet (by
      unfold SmAt
      fun_prop) contDiff_exp.contDiffAt (B := exp $ 2 * BJ) (fun _ _ ↦ by simpa [iteratedDeriv_eq_iterate] using le_of_abs_le $ hg 0 zero_le) (by linarith) fun j _ hj ↦ hg j $ by omega) $ by
    simp only [Ke]
    gcongr
    all_goals linarith
  rw [mul_div_assoc', div_mul_eq_mul_div]
  bound
  intro k hk
  rw [EventuallyEq.iteratedDeriv_eq k]
  exact le_trans (hdrift eta heta k $ le_trans hk hn) inf_le_left
  exact (hpc.fun_comp _).sub .rfl
  unfold restorationBound
  bound
  field_simp
  linarith
  have ht1 : tau ≤ 1 := min_le_of_left_le inf_le_left
  have htr : tau ≤ _ / 2 := min_le_of_left_le inf_le_right
  use A, N, tolerance, w, T, hT, rho, hm, le_trans (pow_le_of_le_one ht0 ht1 $ by omega) $ by linarith, hshape, (hc.of_le hN).mono inf_le_right,
    le_of_lt hrad, fun eta heta n hn ↦ le_trans (?_ : _ ≤ _ * tau) $ (le_div_iff₀' $ by positivity).mp inf_le_right,
    (hdrift · · · · |>.trans inf_le_right)
  have hfj := (le_of_lt $ hm.2 · · eta heta)
  have hfx : ‖normalizedDebt F c.debt eta‖ ≤ tau := by
    simpa using le_trans (hfj 0 zero_le) $ pow_le_of_le_one ht0 ht1 $ by omega
  have hxball := mem_ball_zero_iff.2 $ lt_of_le_of_lt hfx $ lt_of_le_of_lt htr $ half_lt_self hr0
  rcases n with _ | n
  simp
  exact le_trans (resetSolver.norm_bound _ hxball) $ by bound
  exact le_trans (comp_jet_bound_at (c.debt_smooth.contDiffAt_open parameterInterval_open $ original_interval_interior heta) (resetSolver.smooth.contDiffAt_open isOpen_ball hxball) (fun i hi ↦ hgb i (le_trans hi hn) _ $ mem_closedBall_zero_iff.2 $ le_trans hfx htr) fun i _ hik ↦ le_trans (hfj i $ le_trans hik hn) $ pow_le_pow_of_le_one ht0 ht1 $ by omega) $ by
    gcongr
    exact le_add_of_nonneg_of_le hb0.le $ by gcongr
    exact pow_le_of_le_one ht0 ht1 n.succ_ne_zero
end MatchingConeBounds
end NavierStokes
namespace NavierStokes
open Filter Function MeasureTheory Set AxisCoefficientSpace Metric intervalIntegral
-- === NavierStokes.ActivationHolomorphic ===
namespace ActivationHolomorphic
open scoped Real
open Complex AxisEvaluation AxisHolomorphic CauchyRestriction HolomorphicFamily BoundaryAxisJets NaturalAxisCoefficients NaturalAxisData NaturalEntrance PressureDatum ProfileHistories ReferenceJetBounds ReferencePath StressActivation FromReference ContinuousLinearMap ContinuousMap EvenRadialDescent SmoothParameterIntegral AxisOperators NaturalProfile
def parameterWindow : Window := ⟨-21 / 20, 21 / 20, by norm_num⟩
theorem pWin_sub : parameterWindow.interval ⊆ parameterInterval := by
  unfold parameterInterval Window.interval parameterWindow window
  grind
def pStrip a := parameterInterval ×ℂ Ioo (-(a / 8)) (a / 8)
theorem pStrip_open : IsOpen $ pStrip a := isOpen_Ioo.reProdIm isOpen_Ioo
section
variable (hep : 0 < ep) (A : AxisSpace window ep)

def jTerm r q m (z : ℂ) :=
  ↑(inputJet  A r (m + q) z.re / m.factorial) * (z.im * I) ^ m
def cJet r z := ∑' m, jTerm A r 0 m z
def cProf (p : CPoint) := ∑' r, ↑p.1 ^ r * cJet A r p.2
include hep
open Nat in
theorem jTerm_bd r q m (hz : z ∈ pStrip ep) :
    ‖jTerm A r q m z‖ ≤ norm A * 10⁻¹ ^ r * q ! * (ep⁻¹ * 2 * 2) ^ q * (1 / 2) ^ m := by
  simp [jTerm, -one_div, -inv_pow]
  calc _ ≤ norm A * ((1 / 20) ^ r * ep⁻¹ ^ (m + q) * (2 ^ (m + q) * m ! * q !) * 2 ^ (r + (m + q)) * 1) / m ! * (ep / 8) ^ m := by
        gcongr
        apply le_trans $ inputJet_bound  hep A r _ _
        rw [AxisWeightEstimates.weight, div_eq_mul_inv]
        gcongr
        rw [← add_choose_mul_factorial_mul_factorial m q]
        push_cast
        gcongr
        iterate 2 exact_mod_cast choose_le_two_pow _ _
        bound
        exact le_of_lt $ abs_lt.2 hz.2
    _ = _ := by
        rw [show (10⁻¹ : ℝ) = 1 / 20 * 2 by norm_num, show (1 / 2 : ℝ) = ep⁻¹ * 2 * 2 * (ep / 8) by field_simp; norm_num]
        simp [mul_pow]
        field_simp
        ring

theorem cJet_holo r : DifferentiableOn ℂ (cJet A r) $ pStrip ep := by
  let imT | 0, _ => 0 | m + 1, z => I * jTerm A r 1 m z
  let M0 := norm A * 10⁻¹ ^ r * (ep⁻¹ * 2 * 2)
  have j1_bd m {z} (hz : z ∈ pStrip ep) : ‖jTerm A r 1 m z‖ ≤ M0 * (1 / 2) ^ m := by
    unfold M0
    simpa using jTerm_bd hep A r 1 m hz
  have him_bd m {z} (hz : z ∈ pStrip ep) : ‖imT m z‖ ≤ 2 * M0 * (1 / 2) ^ m := by
    cases m
    all_goals simp [imT, pow_succ, -one_div]
    positivity
    linarith [j1_bd ‹_› hz]
  intro z hz
  have hsi := Summable.of_norm_bounded (summable_geometric_two.mul_left _) (him_bd · hz)
  have hd := hasFDerivAt_tsum_of_isPreconnected (f' := fun m z ↦ smulRightL ℝ ℂ ℂ reCLM (jTerm A r 1 m z) + smulRightL ℝ ℂ ℂ imCLM (imT m z))
    (summable_geometric_two.mul_left $ 3 * M0) pStrip_open
    (((convex_Ioo _ _).linear_preimage reLm).inter $ (convex_Ioo _ _).linear_preimage imLm).isPreconnected
    (fun m z hz ↦ by
      convert! (ofRealCLM.hasFDerivAt.comp z $ (((hasDerivWithinAt_jet A r m $ Ioo_subset_Icc_self hz.1).hasDerivAt $
        Icc_mem_nhds hz.1.1 hz.1.2).div_const m.factorial).hasFDerivAt.comp z reCLM.hasFDerivAt).mul $ (((hasDerivAt_pow m $ z.im * I).hasFDerivAt.restrictScalars ℝ).comp z $
        (ofRealCLM.hasFDerivAt.comp z imCLM.hasFDerivAt).mul_const I) using 1
      ext dz
      cases m
      all_goals simp [jTerm, imT, Nat.factorial_succ]
      field_simp
      ring)
    (fun m z hz ↦ le_trans (norm_add_le _ _) $ by
      simp [-one_div]
      linarith [j1_bd m hz, him_bd m hz]) hz (.of_norm_bounded (summable_geometric_two.mul_left _) (jTerm_bd hep A r 0 · hz)) hz
  rw [(((smulRightL ℝ ℂ ℂ reCLM).hasSum (Summable.of_norm_bounded (summable_geometric_two.mul_left M0) (j1_bd · hz)).hasSum).add $ (smulRightL ℝ ℂ ℂ imCLM).hasSum hsi.hasSum).tsum_eq, hsi.tsum_eq_zero_add] at hd
  exact (hd.complexOfReal_hasFDerivAt $ by simp [imT, tsum_mul_left]).differentiableAt.differentiableWithinAt

theorem cProf_reg (hLm : 0 < Lm) :
    Regular (Ioo (-(5 / Lm)) $ 5 / Lm) (pStrip ep) fun p ↦ cProf A (Lm * p.1, p.2) := by
  have h35 : Summable fun r ↦ 5 ^ r * (norm A * 10⁻¹ ^ r * 2) :=
    (summable_geometric_two.mul_left $ norm A * 2).congr fun r ↦ by
      rw [show (1 / 2 : ℝ) = 5 * 10⁻¹ by norm_num, mul_pow]
      ring
  have hb r z hz : ‖cJet A r z‖ ≤ norm A * 10⁻¹ ^ r * 2 :=
    tsum_of_norm_bounded (hasSum_geometric_two.mul_left _) fun m ↦ by simpa using jTerm_bd hep A r 0 m hz
  have hhol_x {x : ℝ} (hx : x ∈ Ioo _ 5) :=
    differentiableOn_tsum_of_summable_norm h35
      (cJet_holo hep A · |>.const_mul _) pStrip_open
      fun r z hz ↦ by
        rw [norm_mul, norm_pow, norm_real]
        gcongr
        exact le_of_lt $ abs_lt.2 hx
        exact hb r _ hz
  exact spec_comp (fun x hx ↦ by simpa [← neg_div, div_lt_iff₀ hLm, lt_div_iff₀ hLm, mul_comm] using hx) ⟨fun ⟨x0, z0⟩ ⟨hx0, hz0⟩ ↦ by
    choose σ hs0 hDisk using nhds_basis_closedBall.mem_iff.1 $ pStrip_open.mem_nhds hz0
    let Cr r :=
      ContinuousMap.mk _ ((cJet_holo hep A r).continuousOn.mono hDisk).restrict
    have hG_bd r {w} (hw : w ∈ ball (0 : ℂ) 5) : ‖w ^ r • Cr r‖ ≤ 5 ^ r * (norm A * 10⁻¹ ^ r * 2) := by
      rw [norm_smul, norm_pow]
      gcongr
      exact le_of_lt $ mem_ball_zero_iff.1 hw
      exact (norm_le _ $ by positivity).2 (hb r _ $ hDisk ·.2)
    exact ((contDiffOn_of_disk_family z0 hs0 ((((differentiableOn_tsum_of_summable_norm h35 (fun r ↦ (differentiableOn_id.pow r).smul_const $ Cr r) isOpen_ball
        fun r _ ↦ hG_bd r).contDiffOn isOpen_ball).restrict_scalars ℝ).comp ofRealCLM.contDiff.contDiffOn
        fun x hx ↦ by simpa using abs_lt.mpr hx)
      (fun x hx ↦ (hhol_x hx).mono $ subset_trans ball_subset_closedBall hDisk) fun x hx z ↦ by
        simpa [Cr] using (evalCLM ℂ z).map_tsum (.of_norm_bounded h35 fun r ↦ hG_bd r $ by simpa using abs_lt.mpr hx : Summable fun r ↦ (x : ℂ) ^ r • Cr r)).contDiffAt_open
      (isOpen_Ioo.prod isOpen_ball) ⟨hx0, mem_ball_self hs0⟩).contDiffWithinAt, fun _ ↦ hhol_x⟩
end

variable {S Om Om' F G}
def rampStep (w : Rfn) G (p : CPoint) :=
  G (0, p.2) + cPrimitive (fun q ↦ (w q.1 : ℂ) * radialPartial G q) p

def realProfileField {D} (P : Profiles D) : Fin 4 → ProfileHistories.Field :=
  ![P.f, P.U, P.Ubar, P.pressure]

structure InitialTube (N : Input) h (P0 : ℝ → ℝ) (Om : Set ℂ) where
  isOpen : IsOpen Om
  real_mem : ∀ et ∈ Icc (-1 : ℝ) 1, ↑et ∈ Om
  elliptic_ne_zero : ∀ z ∈ Om, complexL h z ≠ 0
  fields : ℝ → ℝ → ℝ → Fin 4 → CField
  signed_regular : ∀ {T dl}, 0 < T → 0 < dl → 2 * dl < rampLimit → ∀ κ i,
    Regular univ Om $ signedSquare $ fields T κ dl i
  real_profiles : ∀ {T dl} (hT : 0 < T) (hdl : 0 < dl) (hdlT : 2 * dl < rampLimit)
    κ (hP0 : Sm P0) i x {et}, et ∈ parameterInterval →
    fields T κ dl i (x, ↑et) = ↑(realProfileField (histories N hT hdl hdlT κ P0 hP0) i (x, et))

open Input Regular AnalyticInputs in
theorem exists_tube_of_pressure_eq {h j sg Lm C} {g a : ℝ → ℝ} {cap}
    (hp : Admissible g a cap) {P0} (hP0 : P0 = pressure g a) {d : AnalyticInputs h j sg P0}
    (F : CoefficientProfile d Lm C) (hLm : 0 < Lm) (hsmall : SmallParameters h j) (hsg : 0 < sg) :
    ∃ rh, 0 < rh ∧ Nonempty (InitialTube (referenceInput F hLm) h P0 $ parameterTube parameterWindow rh) := by
  subst hP0
  let N := referenceInput F hLm
  let att (F G : CField) p := if p.1 ≤ endpoint N then F p else G (logTime N p.1, p.2)
  let ex (F : CField) (p : CPoint) := F (endpoint N * rexp p.1, p.2)
  let R := 5 / Lm
  have hR : -R < 0 := neg_neg_of_pos $ by positivity
  let J := Ioo (-R) R
  let Om0 := pStrip d.epsilon ∩ regularSet h j sg
  let φ z := exp (Lm * axisPhase h j sg z) / C
  let f0 (p : CPoint) := φ p.2 * cProf F.coefficients.1 (Lm * p.1, p.2)
  let U0 (p : CPoint) :=
    complexU j p.2 + Lm⁻¹ * cProf F.coefficients.2 (Lm * p.1, p.2)
  have h0r x (et : ℝ) : f0 (x, et) = f N (x, et) ∧ U0 (x, et) = U N (x, et) := by
    simp +zetaDelta [ofNatural, F.f_eq, F.U_eq]
    unfold angularField axialField angularProfile affineProfile pullback rescalePoint realAmplitude complexU NaturalAxisData.U cProf profile cJet jTerm coefficient
    simp [ofReal_tsum, zero_pow_eq]
  have hf0 : Regular J Om0 f0 :=
    (reg_param fun z hz ↦ by
      have := phase_analytic d z $ covers d _ (Ioo_subset_Icc_self hz.1.1) $ by
        simp [dist_eq_re_im, Real.sqrt_sq_eq_abs]
        linarith [abs_lt.2 hz.1.2, radius_gap d, d.epsilon_pos]
      fun_prop).mul $
      (cProf_reg d.epsilon_pos _ hLm).mono inter_subset_left
  let I0 := Icc 0 $ 41 / 10 / Lm
  have hIcc : I0 ⊆ J := Icc_subset_Ioo hR $ div_lt_div_of_pos_right (by norm_num) hLm
  choose rh hrh hrhO using (isCompact_Icc.prod $ isCompact_Icc.image continuous_ofReal).exists_thickening_subset_open
    ((continuous_re.comp_continuousOn hf0.smooth.continuousOn).isOpen_inter_preimage
      (isOpen_Ioo.prod $ pStrip_open.inter $ regularSet_open _ _ _) isOpen_Ioi) (by
    rintro ⟨x, z⟩ ⟨hx, et, het, rfl⟩
    use ⟨hIcc hx, ⟨pWin_sub het, by simpa using d.epsilon_pos⟩, real_mem_regularSet hsmall hsg $ Ioo_subset_Icc_self $ pWin_sub het⟩
    have hY0 := mul_nonneg hLm.le hx.1
    have hY1 := (le_div_iff₀' hLm).1 hx.2
    simp [h0r]
    exact F.family.positive _ ⟨by
      unfold rescalePoint
      grind, pWin_sub het⟩ hY0 hY1)
  let Om := parameterTube parameterWindow rh
  have hOm : IsOpen Om := by
    simp [Om, parameterTube, setOf_exists]
    exact isOpen_iUnion fun _ ↦ isOpen_const.inter isOpen_ball
  have hlog : MapsTo (endpoint N * rexp ·) (Iio rampLimit) I0 := by
    intro t ht
    unfold N endpoint referenceInput ofNatural
    simp [div_mul_eq_mul_div]
    constructor
    positivity
    gcongr
    linarith [(Real.lt_log_iff_exp_lt $ by norm_num).1 ht]
  have hpos {t} (ht : t < rampLimit) {z} : z ∈ Om → (endpoint N * rexp t, z) ∈ _ := fun ⟨et, het, hz⟩ ↦
    hrhO $ mem_thickening_iff.2 ⟨_, mk_mem_prod (hlog ht) $ mem_image_of_mem _ het, by simpa⟩
  have hsubOm : Om ⊆ Om0 := fun _ hz ↦ (hpos rampLimit_pos hz).1.2
  have hf0O := mono hf0 hsubOm
  have hu0O : Regular J Om U0 :=
    (reg_param fun _ _ ↦ by
      unfold complexU
      fun_prop).add $
      (reg_param analyticOnNhd_const).mul $
        (cProf_reg d.epsilon_pos _ hLm).mono $ subset_trans hsubOm inter_subset_left
  have hp0 := spec_comp (hlog.mono_right hIcc) hf0O
  let Lf := log ∘ ex f0
  have hatt {F G} (hF : Regular J Om F) (hG : Regular univ Om G)
      (heq : EqOn G (ex F) $ Iic 0 ×ˢ Om) :
      Regular (Ioi $ -R) Om $ att F G := by
    constructor
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    by_cases hx : 0 < p.1
    apply ((hG.smooth.contDiffAt $ prod_mem_nhds univ_mem $ hOm.mem_nhds hp.2).comp p
      $ ((contDiffAt_fst.div_const _).log (div_pos hx N.endpoint_pos).ne').prodMk contDiffAt_snd).congr_of_eventuallyEq
    filter_upwards [prod_mem_nhds (Ioi_mem_nhds hx) $ hOm.mem_nhds hp.2] with q ⟨hq, hz⟩
    unfold att
    split_ifs
    exact .symm $ (heq $ mk_mem_prod ((logTime_le_iff N hq).2 $ by simpa) hz).trans $ congrArg (F ⟨·.1, q.2⟩) $ fromLog_logTime N hq (η := 0)
    rfl
    apply (hF.smooth.contDiffAt $ prod_mem_nhds (Ioo_mem_nhds hp.1 $ by linarith) $ hOm.mem_nhds hp.2).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually $ Iio_mem_nhds $ lt_of_le_of_lt (le_of_not_gt hx) N.endpoint_pos] with q hq
    grind
    intro x hx
    dsimp [att]
    split_ifs with hxe
    exact holomorphic hF x ⟨hx, lt_of_le_of_lt hxe $ div_lt_div_of_pos_right (by norm_num) hLm⟩
    exact holomorphic hG _ trivial
  have reg_ramp {S w} (hS : IsOpen S) (hS0 : Iic 0 ⊆ S)
      (hw : Sm w) (hw1 : ∀ s ≤ 0, w s = 1)
      (hsupp : ∀ x ∉ S, ∀ᶠ y in 𝓝 x, w y = 0) ⦃G⦄ (hG : Regular S Om G) :
      Regular univ Om (rampStep w G) ∧ EqOn (rampStep w G) G (Iic 0 ×ˢ Om) ∧
      ∀ {g : ProfileHistories.Field}, SmOn g (S ×ˢ parameterInterval) → (∀ x ∈ S, ∀ et ∈ parameterInterval, G (x, et) = g (x, et)) →
        ∀ x ∈ univ, ∀ et ∈ parameterInterval, rampStep w G (x, et) =
          ↑(g (0, et) + primitive (fun p ↦ w p.1 * ProfileHistories.radialPartial g p) (x, et)) := by
    have hD := radialPartial_contDiffOn hS hOm hG.smooth
    have h0 := hS0 self_mem_Iic
    use (spec_comp (fun _ _ ↦ h0) hG).add $ primitive ⟨fun p hp ↦ by
        by_cases hx : p.1 ∈ S
        exact (((ofRealCLM.contDiff.comp hw).comp contDiff_fst).contDiffAt.mul
            $ hD.contDiffAt_open (hS.prod hOm) ⟨hx, hp.2⟩).contDiffWithinAt
        apply ((contDiffAt_const (c := 0)).congr_of_eventuallyEq _).contDiffWithinAt
        filter_upwards [continuousAt_fst.eventually $ hsupp _ hx] with q hq
        simp_all,
       fun x _ ↦ by
        by_cases hx : x ∈ S
        exact (radialPartial_holomorphic hS hOm hG.smooth hG.holomorphic hx).const_mul (w x : ℂ)
        simp [(hsupp x hx).self_of_nhds]⟩
      isOpen_univ hOm $ starConvex_univ 0
    constructor
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have hu : MapsTo (·, z) (uIcc 0 t) (S ×ˢ Om) := fun s hs ↦ ⟨hS0 $ by grind [uIcc], hz⟩
    have hd s hs : HasDerivAt (fun x ↦ G (x, z)) (radialPartial G (s, z)) s :=
      ((hG.smooth.contDiffAt_open (hS.prod hOm) $ hu hs).comp s $ by fun_prop).diffAt.hasDerivAt
    unfold rampStep cPrimitive
    rw [integral_congr (g := fun s ↦ radialPartial G (s, z)) fun s hs ↦ by simp_all, integral_eq_sub_of_hasDerivAt hd (hD.continuousOn.comp (by fun_prop) hu).intervalIntegrable]
    ring
    intro g hg heq x _ et het
    simp [rampStep, heq 0 h0 et het]
    exact (integral_congr fun y _ ↦ by
        by_cases hy : y ∈ S
        simp [EvenRadialDescent.radialPartial, (EventuallyEq.deriv_eq $ eventually_of_mem (hS.mem_nhds hy) (heq · · et het)).trans (radial_deriv $ hg.contDiffAt $ prod_mem_nhds (hS.mem_nhds hy) $ parameterInterval_open.mem_nhds het).ofReal_comp.deriv]
        simp [(hsupp y hy).self_of_nhds]).trans integral_ofReal
  use rh, hrh, hOm, fun et het ↦ ⟨et, by unfold Window.interval parameterWindow; grind, by simpa⟩,
    fun _ hz ↦ (hsubOm hz).2.1.2, fun T κ dl ↦
      let f := att f0 $ exp ∘ rampStep (damping T κ) (rampStep (slopeCutoff dl) Lf)
      let u := att U0 $ rampStep (damping T κ) $ rampStep (slopeCutoff dl) $ ex U0
      ![f, u, cAverage u, fun p ↦ complexPressure g a p.2 + cPrimitive (f · ^ 2) p]
  all_goals
    intro T dl hT hdl hdlT κ
    have hrl := reg_ramp isOpen_Iio (Iic_subset_Iio.2 rampLimit_pos) (slopeCutoff_smooth dl)
      (fun s hs ↦ slopeCutoff_one hdl $ by linarith)
      fun x hx ↦ (eventually_gt_nhds $ by grind).mono fun _ hy ↦ slopeCutoff_zero hdl hy.le
    have hact :=
      reg_ramp isOpen_univ (subset_univ _) (damping_smooth T κ) (fun s hs ↦ sub_eq_self.2 $ activation_zero hT κ hs) $ by simp
    choose hF1 hF2 hF3 using hrl (G := Lf) ⟨fun p hp ↦ (contDiffAt_log $ .inl (hpos hp.1 hp.2).2).restrict_scalars ℝ |>.comp_contDiffWithinAt p $ smooth hp0 p hp,
      fun x hx z hz ↦ (holomorphic hp0 x hx z hz).clog $ .inl (hpos hx hz).2⟩
    choose hU1 hU2 hU3 using hrl $ spec_comp (hlog.mono_right hIcc) hu0O
    choose hF4 hF5 hF6 using hact hF1
    choose hU4 hU5 hU6 using hact hU1
  intro i
  have hcf :=
    hatt hf0O ⟨hF4.smooth.cexp, (holomorphic hF4 · · |>.cexp)⟩ fun p hp ↦ by
      rw [hF5 hp, hF2 hp]
      exact exp_log $ ne_of_apply_ne re (hpos (lt_of_le_of_lt hp.1 rampLimit_pos) hp.2).2.ne'
  have hcU := hatt hu0O hU4 $ hU5.trans hU2
  apply spec_comp fun r _ ↦ lt_of_lt_of_le hR $ sq_nonneg r
  fin_cases i
  exact hcf
  exact hcU
  exact average hcU isOpen_Ioi hOm $ (convex_Ioi _).starConvex hR
  exact (reg_param $ (complexPressure_analytic hp).mono fun _ hz ↦ (hsubOm hz).2.1.1).add $ primitive (pow hcf 2) isOpen_Ioi hOm $ (convex_Ioi _).starConvex hR
  intro hP0 i x et het
  unfold att ex realProfileField FromReference.histories cAverage cPrimitive
  fin_cases i
  all_goals simp +contextual [apply_ite ofReal, FromReference.f, FromReference.U, refF, refU, activatedAngular, controlled, Profiles.pressure, Profiles.Ubar, h0r, het,
      hF6 (refLog_smooth N hdl hdlT) $ hF3 N.logF_smooth fun r hr et' het' ↦ (congrArg log (h0r _ _).1).trans (ofReal_log $ le_of_lt $ fromLog_f_pos N $ emem hr het').symm,
      hU6 (refAxial_smooth N hdl hdlT) $ hU3 N.logU_smooth fun _ _ _ _ ↦ (h0r _ _).2, ProfileHistories.average, ProfileHistories.primitive, ← integral_ofReal, N]
end ActivationHolomorphic
-- === NavierStokes.ReservedPatches ===
namespace ReservedPatches
open OutgoingProfile OutgoingDilation OutgoingSchedule Parameters OutgoingTail Real TerminalCompensation HeatTailEdit PulseAmplitude
open HeatedOutgoing hiding U
variable {X : ℝ}
inductive Slot where
  | modulation
  | heat
  | positive
  | mean
  deriving DecidableEq
def leftOffset : Slot → ℝ
  | .modulation => -25
  | .heat => -20
  | .positive => -14
  | .mean => -8
def rightOffset : Slot → ℝ
  | .modulation => -20
  | .heat => -15
  | .positive => -9
  | .mean => -3
variable (F : Profile)
def leftClock s :=
  pulseStart F + leftOffset s
def rightClock s :=
  pulseStart F + rightOffset s
def left XR s :=
  radius XR $ leftClock F s
def right XR s :=
  radius XR $ rightClock F s
def window XR s :=
  Ioo (left F XR s) $ right F XR s
theorem radius_strictMono (hXR : 0 < XR) :
    StrictMono $ radius XR :=
  exp_strictMono.const_mul hXR
variable (XR : ℝ)
theorem clock_inside_wait s :
    holdStart F < leftClock F s ∧ rightClock F s < pulseStart F := by
  unfold leftClock rightClock pulseStart leftOffset rightOffset
  grind [wait_gt F]

theorem right_eq_left_mul_exp s :
    right F XR s = left F XR s * exp 5 := by
  unfold right left radius rightClock leftClock leftOffset rightOffset
  simp only [mul_assoc, ← exp_add]
  grind
def innerLower : Slot → ℝ
  | .heat => lower compensationPatch (0 : Fin 3)
  | _ => exp 1
def innerUpper : Slot → ℝ
  | .heat => upper compensationPatch (2 : Fin 3)
  | _ => exp 4
def supportLeft s :=
  left F XR s * innerLower s
def supportRight s :=
  left F XR s * innerUpper s
variable (s)
def radialLeft :=
  sqrt $ 2 * left F XR s
def radialRight :=
  sqrt $ 2 * right F XR s
def radialSupportLeft :=
  sqrt $ 2 * supportLeft F XR s
def radialSupportRight :=
  sqrt $ 2 * supportRight F XR s
def radialWindow :=
  Ioo (radialLeft F XR s) $ radialRight F XR s
def radialClosedPatch :=
  Icc (radialSupportLeft F XR s) $ radialSupportRight F XR s
def xAmplitude eta :=
  radialAmplitude F.P F.dropLength F.lam
    F.holdStart * shape eta *
      exp ((1 / 2 + F.lam) * (log XR + F.holdStart))
theorem xAmplitude_pos eta : 0 < xAmplitude F XR eta := by
  have := F.P_pos
  unfold xAmplitude radialAmplitude shape
  positivity
theorem xAmplitude_contDiff : Sm $ xAmplitude F XR :=
  (contDiff_const.mul shape_contDiff).mul contDiff_const
def radialAmplitude eta :=
  xAmplitude F XR eta * 2 ^ (1 / 2 + F.lam)
theorem radialAmplitude_pos eta :
    0 < radialAmplitude F XR eta :=
  mul_pos (xAmplitude_pos F XR eta) $ rpow_pos_of_pos two_pos _
theorem radialAmplitude_shape eta :
    radialAmplitude F XR eta = radialAmplitude F XR 0 / (1 + eta ^ 2) := by
  unfold radialAmplitude xAmplitude shape
  ring
theorem square_half_power {lam R : ℝ} (hR : 0 < R) :
    (R ^ 2 / 2) ^ (-(1 / 2 + lam)) =
      2 ^ (1 / 2 + lam) * R ^ (-1 - 2 * lam) := by
  rw [div_rpow (by positivity) zero_le_two, rpow_neg zero_le_two, ← rpow_natCast, ← rpow_mul hR.le]
  grind
variable (hXR : 0 < XR)
include hXR
variable (s : Slot)
theorem left_pos :
    0 < left F XR s := radius_pos XR _ hXR
theorem left_lt_right :
    left F XR s < right F XR s := by
  simp [right_eq_left_mul_exp, left_pos F XR hXR s]
theorem right_pos :
    0 < right F XR s := radius_pos XR _ hXR
theorem mem_window_pos (hX : X ∈ window F XR s) : 0 < X :=
  lt_trans (left_pos F XR hXR s) hX.1
theorem support_margins :
    left F XR s < supportLeft F XR s ∧
      supportLeft F XR s < supportRight F XR s ∧
      supportRight F XR s < right F XR s := by
  unfold supportLeft supportRight innerLower innerUpper TerminalCompensation.lower TerminalCompensation.upper compensationPatch
  cases s
  all_goals norm_num [right_eq_left_mul_exp, left_pos F XR hXR _]
  exact upper_lt_right compensationPatch 2
def momentPatch := Patch.mk _ _
  (lt_trans (left_pos F XR hXR s) (support_margins F XR hXR s).1)
  (support_margins F XR hXR s).2.1
theorem radialLeft_pos :
    0 < radialLeft F XR s :=
  sqrt_pos.mpr $ mul_pos two_pos $ left_pos F XR hXR s
theorem radial_support_margins :
    radialLeft F XR s < radialSupportLeft F XR s ∧
      radialSupportLeft F XR s < radialSupportRight F XR s ∧
      radialSupportRight F XR s < radialRight F XR s := by
  repeat' constructor
  all_goals apply sqrt_lt_sqrt
  all_goals linarith [support_margins F XR hXR s, left_pos F XR hXR s]
theorem radial_left_lt_right :
    radialLeft F XR s < radialRight F XR s := by linarith [radial_support_margins F XR hXR s]
theorem radialSupportLeft_pos :
    0 < radialSupportLeft F XR s := by linarith [radialLeft_pos F XR hXR s, radial_support_margins F XR hXR s]
theorem radial_mem_window
    (hR : R ∈ radialWindow F XR s) : R ^ 2 / 2 ∈ window F XR s := by
  constructor
  all_goals linarith [lt_sq_of_sqrt_lt hR.1, (lt_sqrt $ le_trans (sqrt_nonneg _) hR.1.le).1 hR.2]
theorem radial_closedPatch_subset :
    radialClosedPatch F XR s ⊆ radialWindow F XR s :=
  (radial_support_margins F XR hXR s).elim fun h1 h2 ↦ Icc_subset_Ioo h1 h2.2
theorem heated_fields c {s} eta (hX : X ∈ window F XR s) (hs : s ≠ .heat := by decide) :
    HeatedOutgoing.U F XR (X, eta) = 0 ∧
      E F XR c (X, eta) =
        xAmplitude F XR eta * X ^ (-(1 / 2 + lam F)) := by
  have hp := mem_window_pos F XR hXR s hX
  have hc := clock_inside_wait F s
  have hr := le_of_lt $ lt_trans ((lt_iff_lt_of_le_iff_le $ radius_le_iff hXR hp).1 hX.2) hc.2
  have hlo := le_trans hc.1.le $ (radius_le_iff hXR hp).1 hX.1.le
  use axial_shaped_wait hlo hr
  trans OutgoingDilation.E F XR (X, eta)
  swap
  unfold OutgoingDilation.E Profile.E clock xAmplitude at *
  rw [F.logE_before eta $ le_trans hr $ pulseStart_le_endpoint _, angular, radialAmplitude_hold (dropLength_pos F) (by rfl) hlo, rpow_def_of_pos hp]
  simp only [mul_assoc, ← exp_add, log_div hp.ne' hXR.ne']
  ring_nf
  cases s
  exact E_before_patch F XR c eta X hXR hp hX.2.le
  contradiction
  all_goals
    unfold HeatedOutgoing.E patchIncrement
    rw [heatE_before hXR hp $ le_of_lt $ (lt_iff_lt_of_le_iff_le $ radius_le_iff hXR hp).2 $ by grind [switchStart, flattenEnd_gt_core, releaseStart_gt_flattenEnd, tailStart_gt_release, pulseStart_le_endpoint], patch_off, mul_zero, add_zero]
    apply notMem_Icc_of_gt
    rw [lt_div_iff₀' $ patchRadius_pos hXR]
    apply lt_of_le_of_lt _ hX.1
    unfold patchRadius left radius patchClock leftClock leftOffset
    simp [mul_assoc, ← exp_add]
    gcongr XR * exp ?_
    linarith
end ReservedPatches
-- === NavierStokes.ActualSlowAxis ===
namespace ActualSlowAxis
open ActivationHolomorphic SlowRecursion LocalHierarchy Classical ProfileHistories Profiles Real ReferenceJetBounds ReferencePath StressActivation.FromReference AxisHolomorphic NaturalAxisCoefficients NaturalEntrance NaturalAxisData InitialTube
open Complex hiding exp
variable {eta X} {P0 : Rfn} {S : ℝ}
def parameterDomain Ω :=
  Ω ∩ (starRingEnd ℂ) ⁻¹' Ω ∩ re ⁻¹' parameterInterval

theorem histories_congr_below {D D'} (P : Profiles D) (Q : Profiles D') (hX : 0 ≤ X)
    (hP0 : pressure0 P eta = pressure0 Q eta) (hf : ∀ Y ∈ Icc 0 X, f P (Y, eta) = f Q (Y, eta))
    (hu : ∀ Y ∈ Icc 0 X, U P (Y, eta) = U Q (Y, eta)) :
    Ubar P (X, eta) = Ubar Q (X, eta) ∧ pressure P (X, eta) = pressure Q (X, eta) := by
  use integral_congr fun t ht ↦ hu _ $ by
    simp_all
    constructor
    all_goals nlinarith
  unfold pressure
  congr 1
  exact integral_congr fun Y hY ↦ by simp_all
section
variable {N h Ω} (E : InitialTube N h P0 Ω)
include E in
theorem domain (hS : 0 < S) : Domain S (parameterDomain Ω) h := ⟨
  hS,
  (E.isOpen.inter $ E.isOpen.preimage continuous_conj).inter $ parameterInterval_open.preimage continuous_re,
  by simp_all [parameterDomain],
  (elliptic_ne_zero E · ·.1.1)⟩
section
variable (N : Input) (δ : ℝ)
def axisRadius := sqrt (N.endpoint * exp δ) + 1
theorem axisRadius_pos : 0 < axisRadius N δ := by
  unfold axisRadius
  positivity
end
section
variable {T δ : ℝ} (hT : 0 < T) (hd : 0 < δ) (hdT : 2 * δ < rampLimit) (κ : ℝ) (hP0 : Sm P0)
def element S (i : Fin 4) : AxisFunction S $ parameterDomain Ω :=
  ⟨_, (signed_regular E hT hd hdT κ i).smooth.mono $ prod_mono (subset_univ _) $ subset_trans inter_subset_left inter_subset_left,
    fun r _ ↦ ((signed_regular E hT hd hdT κ i).holomorphic r trivial).mono $ subset_trans inter_subset_left inter_subset_left,
    by simp [signedSquare],
    fun r _ eta heta ↦ by simp [signedSquare, real_profiles E hT hd hdT κ hP0 i _ (et := eta) heta.2]⟩
def base (C : ℝ) {S} (hS : 0 < S) : Coefficient S $ parameterDomain Ω :=
  makeBase (domain E hS)
    (realConstant S _ C * element E hT hd hdT κ hP0 S 0)
    (element E hT hd hdT κ hP0 S 1) (element E hT hd hdT κ hP0 S 2) $ element E hT hd hdT κ hP0 S 3
variable (C : ℝ)
def hierarchy :=
  let hc := axisRadius_pos N δ
  buildLocalHierarchy (domain E $ radius_pos hc zero_lt_one 0) hc zero_lt_one C
    $ base E hT hd hdT κ hP0 C $ radius_pos hc zero_lt_one 0
theorem hierarchy_base_values (hX : 0 ≤ X) (heta : eta ∈ parameterInterval) :
    let A := hierarchy E hT hd hdT κ hP0 C
    let P := histories N hT hd hdT κ P0 hP0
    profile (coefficients A 0 0) (X, eta) = C * f P (X, eta) ∧
    profile (coefficients A 0 1) (X, eta) = U P (X, eta) ∧
    profile (coefficients A 0 3) (X, eta) = pressure P (X, eta) := by
  simp [starts]
  unfold base makeBase profile element signedSquare realConstant
  simp [sq_sqrt hX, real_profiles E hT hd hdT κ hP0 _ X heta, realProfileField]
end
end
open PressureDatum
variable {h j σ Λ C} {g a cap} (hp : Admissible g a cap)
  (hP0 : P0 = pressure g a) {d : AnalyticInputs h j σ P0}
  (F : CoefficientProfile d Λ C) (hLam : 0 < Λ)
  (hsmall : SmallParameters h j) (hsig : 0 < σ)
def tubeWidth := choose $ exists_tube_of_pressure_eq hp hP0 F hLam hsmall hsig
def constructedTube : InitialTube (referenceInput F hLam) h P0
    $ parameterTube parameterWindow $ tubeWidth hp hP0 F hLam hsmall hsig :=
  choice (choose_spec $ exists_tube_of_pressure_eq hp hP0 F hLam hsmall hsig).2
include hp hP0 in
theorem actualPressure_smooth : Sm P0 := hP0 ▸ pressure_contDiff hp
def fromNatural {T δ : ℝ} (hT : 0 < T) (hd : 0 < δ) (hdT : 2 * δ < rampLimit) κ :=
  hierarchy (constructedTube hp hP0 F hLam hsmall hsig) hT hd hdT κ (actualPressure_smooth hp hP0) C
end ActualSlowAxis
-- === NavierStokes.NaturalCoefficientBridge ===
namespace NaturalCoefficientBridge
open SimilarityProfile hiding D L
open SlowExpansionResidual SlowProfiles ActivationStocks ActualSlowAxis CoordinateAlgebra NaturalProfile ProfileFamily IsNaturalSolution ProfileHistories Profiles ReferencePath Input SlowResidualMatching StressActivation.FromReference SlowDivergence ReferenceJetBounds ActivationHolomorphic PressureDatum AxisHolomorphic LeadingStress TransitionRamp PositiveAxisExistence NaturalEntrance Complex SlowRecursion LocalHierarchy PositiveAxisSystem Real
open NaturalAxisBridge hiding partialEta
variable {P0 : Rfn}
section
variable (C : ℝ) {f : InnerProfile} {w : InnerPoint}
section
variable (hf : DfAt f w)
include hf
theorem partialX_const_mul :
    partialX (C * f ·) w = C * partialX f w := by
  simp [partialX, fderiv_const_mul hf]
theorem partialEta_const_mul :
    partialEta (C * f ·) w = C * partialEta f w := by
  simp [partialEta, fderiv_const_mul hf]
end
variable (hf : SmAt f w)
include hf
theorem secondX_eq_slice :
    partialY f w = partialX f w ∧ NaturalAxisBridge.partialEta f w = partialEta f w ∧ iteratedDeriv 2 (fun x ↦ f (x, w.2)) w.1 = partialX (partialX f) w := by
  use (radialPartial_eq_partialY hf).symm, (parameterPartial_eq_partialEta hf).symm
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  symm
  exact (radialPartial_eq_partialY $ partialX_smoothAt hf $ by simp).trans (EventuallyEq.deriv_eq $ by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const) $ (hf.of_le $ nat_le_infty 1).eventually $ by simp] with x hx
    exact (partialX_hasDerivAt hx.differentiableAt_one).deriv.symm)
theorem secondX_const_mul :
    partialX (partialX (C * f ·)) w = C * partialX (partialX f) w := by
  simp [← (secondX_eq_slice $ contDiffAt_const.mul hf).2.2, ← (secondX_eq_slice hf).2.2]
end
def zeroSequence (f : InnerProfile) n :=
  if n = 0 then f else fun _ ↦ 0
section
variable (h) (f : SlowProfiles) (w : InnerPoint)
attribute [local simp] transportCoefficient recurrence transportLinear transportPair slowOrder SlowExpansionResidual.convolution angularCoefficient axialCoefficient axialPressureSource
theorem angular_zero_formula :
    angularCoefficient h f 0 w =
      T h (angularExponent h) (phi f 0) w -
        2 * (w.1 * partialX (partialX $ phi f 0) w + 2 * partialX (phi f 0) w) +
        (flux f 0 w * (partialX (phi f 0) w + phi f 0 w / w.1) +
          axial f 0 w * Z h (angularExponent h) (phi f 0) w) := by
  simp
theorem axial_zero_formula :
    axialCoefficient h f 0 w =
      T h (axialExponent h) (axial f 0) w -
        2 * (w.1 * partialX (partialX $ axial f 0) w + partialX (axial f 0) w) +
        Z h (pressureExponent h) (pressure f 0) w +
        (flux f 0 w * partialX (axial f 0) w +
          axial f 0 w * Z h (axialExponent h) (axial f 0) w) := by
  simp
end
def initialCore (Λ : ℝ) : Set InnerPoint :=
  Ioo 0 (4 / Λ) ×ˢ parameterInterval
variable {T δ : ℝ}
theorem hierarchy_flux_zero (E : InitialTube N h P0 Ω) (hT : 0 < T) (hd : 0 < δ) (hdT : 2 * δ < rampLimit) κ (hP0 : Sm P0) C {X η} (hX : X ∈ Ioo 0 (axisRadius N δ ^ 2)) (heta : ↑η ∈ parameterDomain Ω) :
    flux (hierarchyProfiles $ hierarchy E hT hd hdT κ hP0 C) 0 (X, η) =
      radialFlux h 0 (histories N hT hd hdT κ P0 hP0).U (X, η) := by
  unfold hierarchyProfiles ofBeta
  simp [starts]
  let P := histories N hT hd hdT κ P0 hP0
  let el := element E hT hd hdT κ hP0 $ radius (axisRadius N δ) 1 0
  let u := el 1
  let k := el 2 - u
  have hv i : profile (el i) =ᶠ[𝓝 (X, η)] realProfileField P i := by
    filter_upwards [prod_mem_nhds (Ioi_mem_nhds hX.1) $ parameterInterval_open.mem_nhds heta.2] with q hq
    unfold el profile element signedSquare
    simpa [sq_sqrt hq.1.le] using congrArg re $ E.real_profiles hT hd hdT κ hP0 i _ hq.2
  have hu : profile u =ᶠ[𝓝 _] U P := hv 1
  have hk : profile k =ᶠ[𝓝 _] average P.U - U P := (hv 2).sub hu
  have hn := N.radialDomain.isOpen.mem_nhds (x := (X, η)) ⟨by
    nlinarith [scale_pos N, hX.1], heta.2⟩
  apply (congrArg _ $ congrArg re $ betaOperator_value _ 0 u k ⟨hX.1, by
    unfold radius
    nlinarith [axisRadius_pos N δ, hX.2]⟩ heta).trans
  unfold newBeta slowPower betaValue actualJet radialFlux partialEta
  simp [hu.eq_of_nhds, hk.eq_of_nhds, hu.fderiv_eq, hk.fderiv_eq, fderiv_sub ((average_smooth  P.U_smooth).contDiffAt hn).diffAt (P.U_smooth.contDiffAt hn).diffAt]
  unfold a dScale edge ell D d L
  grind
theorem fromNatural_coefficients_zero {h j σ Λ C} {g a cap} (hp : Admissible g a cap) (hP0 : P0 = pressure g a) {d} (F : CoefficientProfile d Λ C) (hLam : 0 < Λ) (hsmall : NaturalAxisData.SmallParameters h j) (hsig : 0 < σ) (hT : 0 < T) (hd : 0 < δ) (hdT : 2 * δ < rampLimit) κ {p} (hp0 : p ∈ initialCore Λ)
    (hpeta : ↑p.2 ∈ parameterDomain
      (parameterTube parameterWindow
        $ tubeWidth hp hP0 F hLam hsmall hsig)) :
    let A := fromNatural hp hP0 F hLam hsmall hsig hT hd hdT κ
    angularCoefficient h (hierarchyProfiles A) 0 p = 0 ∧
      axialCoefficient h (hierarchyProfiles A) 0 p = 0 := by
  intro K
  let P := F.family
  let N := referenceInput F hLam
  let hsm := actualPressure_smooth hp hP0
  let E := constructedTube hp hP0 F hLam hsmall hsig
  let Q := histories N hT hd hdT κ P0 hsm
  have hs : IsNaturalSolution h j Λ P0 _ P.f P.U P.Ubar P.Pi := natural P
  have hfe {q} (hq : q.1 < 4 / Λ) : f Q q = f P q ∧ U Q q = U P q := by
    constructor
    all_goals exact (if_pos hq.le).trans $ if_pos hq.le
  have hN := (isOpen_Ioo.prod parameterInterval_open).mem_nhds hp0
  rcases hp0 with ⟨⟨x0, x4⟩, e2⟩
  have hw := natural_mem_of_le_endpoint N ⟨by nlinarith [scale_pos N], e2⟩ x4.le
  have e0 := dmn hw
  choose hb1 hb2 hb3 using fun q (hq : q ∈ initialCore Λ) ↦
    hierarchy_base_values E hT hd hdT κ hsm C hq.1.1.le hq.2
  have hih : ∀ᶠ q in 𝓝 p, Ubar Q q = Ubar P q ∧ pressure Q q = Pi P q := by
    filter_upwards [hN, e0] with w ⟨⟨h0, hq⟩, _⟩ hq'
    rw [← naturalHistories_average P hsm hq', ← naturalHistories_pressure P hsm hq']
    exact (forall₂_and.1 fun Y hY ↦ hfe $ lt_of_le_of_lt hY.2 hq).elim $ histories_congr_below Q _ h0.le rfl
  let g0 : SlowProfiles := ⟨zeroSequence (C * f P ·), zeroSequence P.U, flux (hierarchyProfiles K), zeroSequence P.Pi⟩
  have : flux (hierarchyProfiles K) 0 p = _ := hierarchy_flux_zero E hT hd hdT κ hsm C
      ⟨x0, lt_trans x4 $ lt_of_le_of_lt (le_mul_of_one_le_right N.endpoint_pos.le $ one_le_exp hd.le)
        $ lt_sq_of_sqrt_lt $ lt_add_one _⟩ hpeta
  have hug : ∀ n ≤ 0, axial (hierarchyProfiles K) n =ᶠ[𝓝 p] axial g0 n := by
    simp
    exact eventually_of_mem hN fun q hq ↦ (hb2 _ hq).trans (hfe hq.1.2).2
  have hf := hs.f_smooth.contDiffAt e0
  have := ne_of_gt $ L_pos_parameterInterval hsmall e2
  have : partialEta _ p = partialEta _ p :=
    DFunLike.congr_fun (EventuallyEq.fderiv_eq $ hih.mono fun _ ↦ And.left) _
  have := angular_equation hs p hw
  have := axial_equation hs p hw
  rw [angularCoefficient_congr_germ h 0 (by intros; rfl) hug $ by
    simp
    exact eventually_of_mem hN fun q hq ↦ (hb1 _ hq).trans $ congrArg _ (hfe hq.1.2).1, axialCoefficient_congr_germ h 0 (by intros; rfl) hug $ by
    filter_upwards [hN, hih] with q hq h2 using (hb3 _ hq).trans h2.2]
  unfold g0 zeroSequence
  simp [angular_zero_formula, axial_zero_formula]
  unfold angularExponent axialExponent pressureExponent SimilarityProfile.T Z timeCoeff axialCoeff radialDifferential radialFlux A D CoordinateAlgebra.d transportW transportH NaturalAxisData.A NaturalAxisData.D NaturalAxisData.d NaturalAxisData.L L Profiles.Ubar at *
  rw [partialX_const_mul C hf.diffAt, secondX_const_mul C hf, partialEta_const_mul C hf.diffAt]
  constructor
  all_goals grind [hih.self_of_nhds.1, ne_of_gt x0, hfe x4, secondX_eq_slice hf, secondX_eq_slice $ hs.U_smooth.contDiffAt e0, secondX_eq_slice $ hs.pressure_smooth.contDiffAt e0, secondX_eq_slice $ hs.average_smooth.contDiffAt e0]
end NaturalCoefficientBridge
-- === NavierStokes.AssembledSlowBase ===
namespace AssembledSlowBase
open ProfileHistories hiding Field
open GlobalSlowProfiles Localization Profiles RadialDomain NominalProfile.Witness PulseAmplitude EvenRadialDescent PressureDatum ParametricRadialExtension ParameterWindow PositiveOrderMoments Real SchedulePressure SlowResidualMatching TransportPrimitive ActualSlowAxis PositiveAxisSystem ReservedPatches FiveRowRank OutgoingDilation SlowBorelBase Coefficients SlowDivergence SlowExpansionResidual CoordinateAlgebra ActivationHolomorphic AxisHolomorphic HeatTailEdit StressActivation.FromReference AxisSourceRegularity OutgoingTail TailData
open SimilarityProfile (InnerProfile partialEta partialX)
open SlowStressSupport hiding Smooth Field
variable {U : Set ℂ} {S : Set ℝ} {p : R2} {eta h C R r B : ℝ}
local instance instASBFSlow : CoeOut (Scheme S h C) SlowProfiles := ⟨asSlowProfiles⟩
section
variable (w : ParameterWindow S)
def extendEven 
    (f : EvenProfile S) :=
  extension w f f.smooth f.2.even
theorem extendEven_contDiff f : Sm $ extendEven w f :=
  (w.bump.contDiff.comp contDiff_snd).smul $ halfPlaneExtension_contDiff _
def extendCoreZero r f (p : R2) :=
  cutoff (r / 8) (r / 4) p.1 * extendEven w f p
theorem extendCoreZero_zero_left (hr : 0 < r) f (hp : p.1 ≤ r / 8) : extendCoreZero w r f p = 0 :=
  mul_eq_zero_of_left (cutoff_zero (by linarith) hp) _
variable {w} (f : EvenProfile S)
theorem extendEven_eq (hX : 0 ≤ p.1) (heta : abs p.2 ≤ inner w) :
    extendEven w f p = xProfile f p := by
  rw [extendEven, extension, halfPlaneExtension_eq _ hX, w.bump.one_of_mem_closedBall $ by simpa, one_smul]
  unfold descend xProfile
  simp [parameterMap_eq w heta]
theorem extendEven_zero_exterior (hzero : Exterior B S f) (hX : B ^ 2 / 2 ≤ p.1) : extendEven w f p = 0 := by
  rw [extendEven, extension, halfPlaneExtension_eq _ $ by nlinarith]
  exact smul_eq_zero_of_right _ $ hzero _ (parameterMap_mem w _) _ $ le_sqrt_of_sq_le $ by linarith
end
theorem sq_half (hX : 0 ≤ p.1) : (sqrt (2 * p.1) ^ 2 / 2, p.2) = p := by grind
section
variable (s : Scheme S h C) (hI : uIcc1 ⊆ S)
def commonWindow :=
  parameterWindow s.domain.isOpen hI
def extendedCoefficient n i :=
  extendEven (commonWindow s hI) $ component (profiles s n) i
theorem extendedCoefficient_contDiff n i :
    Sm $ extendedCoefficient s hI n i :=
  extendEven_contDiff _ _
theorem extendedCoefficient_eq n i (hX : 0 ≤ p.1) (heta : abs p.2 ≤ 1) :
    extendedCoefficient s hI n i p = xProfile (component (profiles s n) i) p :=
  extendEven_eq _ hX $ le_trans heta (commonWindow s hI).one_lt_inner.le
variable {n : ℕ} (hn : 0 < n)
include hn
theorem extendedCoefficient_zero_exterior i (hp : s.B ^ 2 / 2 ≤ p.1) : extendedCoefficient s hI n i p = 0 := by
  apply extendEven_zero_exterior _ _ hp
  fin_cases i
  all_goals solve_by_elim [profiles_phi_exterior, profiles_axial_exterior, profiles_beta_exterior, profiles_pressure_exterior]
theorem extended_axial_primitive_zero
    (hX : s.B ^ 2 / 2 ≤ p.1) (heta : abs p.2 ≤ 1) :
    primitive (extendedCoefficient s hI n 1) p = 0 := by
  erw [← sq_half $ le_trans (by positivity) hX, ← massHistory_of_composition (sqrt_nonneg _) fun r hr ↦ ((extendedCoefficient_eq s hI n 1 (p := (_, p.2)) (div_nonneg (sq_nonneg _) zero_le_two) heta).trans $ xProfile_radius _ hr.1 _).symm]
  unfold massHistory primitive
  let e0 := hI $ abs_le.mp heta
  erw [← positiveIntegral_eq_primitive s.B_pos (le_sqrt_of_sq_le $ by linarith)
    fun R hR ↦ mul_eq_zero_of_right _ $ profiles_axial_exterior s n _ e0 R hR]
  simpa [moments, rowDensity, slice] using congrFun (profiles_moments s hn e0) 0
end
def radialPullback {D} (F : Field)
    (hF : SmOn F D) (hD : ∀ X, 0 ≤ X → ∀ eta ∈ S, (X, eta) ∈ D) : EvenProfile S :=
  ⟨fun w ↦ F (w.1 ^ 2 / 2, w.2), ⟨hF.comp (by fun_prop)
    fun w hw ↦ hD _ (by positivity) _ hw.2,
    by simp⟩⟩
structure ZeroOrderSolved (s : Scheme S h C) r : Prop where
  angular : ∀ w, 0 < w.1 → w.1 < r → w.2 ∈ S →
    angularCoefficient h s 0 w = 0
  axial : ∀ w, 0 < w.1 → w.1 < r → w.2 ∈ S →
    axialCoefficient h s 0 w = 0
section
variable {rho inner : ℝ} {base : Fin 5 → InnerProfile} {s : Scheme S h C} {A : SlowRecursion.LocalHierarchy rho U h C base} (L : Localization s A inner) (B0 : BaseAgreement s A inner) (Z0 : ZeroOrderSolved s inner)
include L B0 Z0
section
variable (n : ℕ)
theorem coefficients_zero_inner (hi : p.1 ^ 2 / 2 < inner) (heta : p.2 ∈ S) :
    thetaDensity h C s n p = 0 ∧ zDensity h s n p = 0 := by
  unfold thetaDensity zDensity
  by_cases h0 : p.1 = 0
  simp [h0]
  have : 0 < (radiusPoint p).1 := by
    unfold radiusPoint
    positivity
  cases n
  all_goals simp [Z0.angular _ this hi heta, Z0.axial _ this hi heta, profiles_inner_tangential L B0 _ this hi heta]
theorem densities_smooth :
    Smooth S (thetaDensity h C s n) ∧ Smooth S (zDensity h s n) := by
  have := inner_pos L
  have hsm w (hX : 0 < w.1) (heta : w.2 ∈ S) : SmAt (angularCoefficient h s n) w ∧ SmAt (axialCoefficient h s n) w := by
    have := s.domain.denominator _ heta
    have k {e α m} {v u f source : ℕ → _ → ℝ} (hv : ∀ j, SmAt (v j) w) (hu : ∀ j, SmAt (u j) w) (hf : ∀ j, SmAt (f j) w) (hs : SmAt (source n) w) : SmAt (transportCoefficient h e α m v u f source n) w := by
      have := hX.ne'
      cases n
      all_goals
        unfold transportCoefficient recurrence transportLinear transportPair SlowExpansionResidual.convolution previous SlowExpansionResidual.Z2 SimilarityProfile.T SimilarityProfile.Z timeCoeff axialCoeff partialX partialEta CoordinateAlgebra.L CoordinateAlgebra.d SmAt at *
        fun_prop (disch := assumption)
    constructor
    all_goals apply k
    all_goals solve_by_elim [contDiffAt_fst.mul, (xProfile_contDiffAt s.domain.isOpen · hX heta), contDiffAt_const, Z_smooth]
  constructor
  all_goals
    intro w hw
    apply ContDiffAt.contDiffWithinAt
    by_cases hw0 : w.1 = 0
    apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [((continuousAt_fst.pow 2).div_const 2).eventually_lt continuousAt_const $ by aesop, continuousAt_snd.eventually $ s.domain.isOpen.mem_nhds hw.2] with q h1 h2
    simp [coefficients_zero_inner L B0 Z0 n h1 h2]
    rcases hsm (w.1 ^ 2 / 2, _) (by positivity) hw.2 with ⟨⟩
    delta thetaDensity zDensity radiusPoint
    fun_prop
theorem thetaDensity_smooth :
    Smooth S $ thetaDensity h C s n := (densities_smooth L B0 Z0 n).1
theorem zDensity_smooth :
    Smooth S $ zDensity h s n := (densities_smooth L B0 Z0 n).2
theorem densities_zero_inner (hR : R ∈ Icc 0 (sqrt inner)) (heta : eta ∈ S) :
    thetaDensity h C s n (R, eta) = 0 ∧
    zDensity h s n (R, eta) = 0 :=
  coefficients_zero_inner L B0 Z0 n (by nlinarith [sq_sqrt L.inner_pos.le, hR.1, hR.2, inner_pos L]) heta

def thetaEven :=
  evenCorrection $ stress_smooth s.domain.isOpen
    (thetaDensity_smooth L B0 Z0 n) 2 (sqrt_pos.2 L.inner_pos)
    fun _ he _ hR ↦ (densities_zero_inner L B0 Z0 n hR he).1
def zEven :=
  evenCorrection $ stress_smooth s.domain.isOpen
    (zDensity_smooth L B0 Z0 n) 1 (sqrt_pos.2 L.inner_pos)
    fun _ he _ hR ↦ (densities_zero_inner L B0 Z0 n hR he).2
variable (hR : 0 ≤ R)
include hR
theorem thetaEven_eq :
    thetaEven L B0 Z0 n (R, eta) =
      stress 2 (thetaDensity h C s n) (R, eta) := by
  unfold thetaEven evenCorrection stress
  grind
theorem zEven_eq :
    zEven L B0 Z0 n (R, eta) =
      stress 1 (zDensity h s n) (R, eta) := by
  unfold zEven evenCorrection stress
  grind
end
variable (hI : uIcc1 ⊆ S)
def coefficients : Coefficients := ⟨
  (extendedCoefficient s hI · 1),
  (extendedCoefficient s hI · 0),
  (extendedCoefficient s hI · 3),
  fun n ↦ extendCoreZero (commonWindow s hI) inner $ thetaEven L B0 Z0 n,
  fun n ↦ extendCoreZero (commonWindow s hI) inner $ zEven L B0 Z0 n⟩
theorem coefficients_smooth : SmoothCoefficients $ coefficients L B0 Z0 hI := by
  constructor
  all_goals solve_by_elim [extendEven_contDiff, ContDiff.mul, (cutoff_contDiff _ _).comp contDiff_fst]
variable (n : ℕ) {w : R2}
theorem coefficients_stress_eq
    (hX : 0 ≤ w.1) (heta : abs w.2 ≤ 1) :
    stressTheta (coefficients L B0 Z0 hI) n w = thetaStress h C s n w ∧
    stressAxial (coefficients L B0 Z0 hI) n w = zStress h s n w := by
  have := inner_pos L
  unfold coefficients extendCoreZero thetaStress zStress fromRadius
  constructor
  all_goals
    simp only [extendEven_eq _ hX $ le_trans heta (commonWindow s hI).one_lt_inner.le, show ∀ g, xProfile g w = g _ from fun _ ↦ rfl, thetaEven_eq, zEven_eq, sqrt_nonneg]
    by_cases hp : inner / 4 ≤ w.1
    rw [cutoff_one (by linarith) hp, one_mul]
    rw [stress_inner (a := √inner) _ (fun _ he _ hr ↦ by simp [densities_zero_inner L B0 Z0 n hr he]) _ $ hI $ abs_le.mp heta, mul_zero]
    gcongr
    linarith
theorem coefficients_stress_zero_right (hB : 0 ≤ B) (hTheta : Exterior B S $ stress 2
      $ thetaDensity h C s n) (hZ : Exterior B S $ stress 1
      $ zDensity h s n) (hw : B ^ 2 / 2 ≤ w.1) :
    stressTheta (coefficients L B0 Z0 hI) n w = 0 ∧
    stressAxial (coefficients L B0 Z0 hI) n w = 0 := by
  constructor
  all_goals
    apply mul_eq_zero_of_right _ $ extendEven_zero_exterior _ _ hw
    intro eta he R hR
    simp [thetaEven_eq, zEven_eq, le_trans hB hR]
    aesop
end
variable (d : Domain S h)
theorem fluxHistory_eq {u : EvenProfile S} (D : RadialDomain) (hG : SmOn G D.carrier) (heta : eta ∈ S)
    (hD : (X, eta) ∈ carrier D) (hm : ∀ᶠ t in 𝓝 eta, ∀ r ∈ Icc 0 R, u (r, t) = G (r ^ 2 / 2, t)) (hR : R ^ 2 / 2 = X := by grind) (h0 : 0 ≤ R := by positivity) :
    X * betaFromU d lam u (R, eta) = radialFlux h lam G (X, eta) := by
  subst hR
  have hu := hm.mono fun _ ↦ massHistory_of_composition h0
  rw [betaFromU_eq_fluxHistory d lam u (R, eta) heta, radialFlux, show partialEta _ _ = _ from parameterPartial_average hG hD, fluxHistory, hu.self_of_nhds, hm.self_of_nhds R ⟨h0, le_rfl⟩, show parameterMassHistory u _ = primitive _ _ by
    rw [← massHistory_parameterPartial_on d.isOpen u.smooth heta, ← parameterPartial_primitive hG hD]
    exact (parameter_hasDerivAt d.isOpen (primitive_smooth (D := parameterDomain  d.isOpen) $ contDiffOn_fst.mul u.smooth) heta).unique
      $ (parameterPartial_hasDerivAt (primitive_smooth hG) hD).congr_of_eventuallyEq hu]
  unfold dScale CoordinateAlgebra.D edge CoordinateAlgebra.d ell L
  simp [primitive_eq_mul_average]
  ring
theorem betaFromU_extended lam u (hX : 0 < p.1) (heta : abs p.2 < inner w) :
    p.1 * extendEven w (betaFromU d lam u) p = radialFlux h lam (extendEven w u) p := by
  rw [extendEven_eq _ hX.le heta.le]
  exact fluxHistory_eq d globalRadialDomain
    (extendEven_contDiff w u).contDiffOn (target_subset w $ abs_lt.mp heta) trivial $
      eventually_of_mem (isOpen_Ioo.mem_nhds $ abs_lt.mp heta) fun t ht r hr ↦ by rw [extendEven_eq u _ (abs_lt.mpr ht).le, xProfile_radius u hr.1]; positivity
section
variable {D} (d : Domain S h) (C : ℝ) (P : Profiles D) (hD : ∀ X, 0 ≤ X → ∀ eta ∈ S, (X, eta) ∈ carrier D)
def baseFields : Coefficient S := ⟨
  constant S C * radialPullback _ P.f_smooth hD,
  radialPullback _ P.U_smooth hD,
  betaFromU d 0 $ radialPullback _ P.U_smooth hD,
  radialPullback _ P.pressure_smooth hD⟩
section
variable {d C P hD} (hX : 0 ≤ p.1)
include hX
theorem baseFields_phi :
    xProfile (baseFields d C P hD).phi p = C * f P p :=
  congrArg (C * f P ·) $ sq_half hX
theorem baseFields_axial :
    xProfile (baseFields d C P hD).axial p = P.U p :=
  congrArg _ $ sq_half hX
theorem baseFields_pressure :
    xProfile (baseFields d C P hD).pressure p = pressure P p :=
  congrArg P.pressure $ sq_half hX
end
theorem baseFields_angular (hC : 0 < C) (hR : 0 ≤ R) :
    angularField C (baseFields d C P hD).phi (R, eta) = E P (R ^ 2 / 2, eta) := by
  unfold angularField baseFields radialPullback Profiles.E
  simp [sqrt_sq hR]
  field_simp
theorem baseFields_mass (hR : 0 ≤ R) :
    massHistory (baseFields d C P hD).axial (R, eta) =
      M P (R ^ 2 / 2, eta) :=
  massHistory_of_composition hR fun _ _ ↦ rfl
theorem baseFields_beta_value (hX : 0 < p.1) (heta : p.2 ∈ S) :
    xProfile (baseFields d C P hD).beta p = radialFlux h 0 P.U p / p.1 :=
  eq_div_of_mul_eq hX.ne' $ (mul_comm _ _).trans $ fluxHistory_eq d D P.U_smooth heta  (hD _ hX.le _ heta) $
      .of_forall fun _ _ _ ↦ rfl
end
variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
def nominalOuterX :=
  W.radius ⊔ (pulseEndRadius F W.radius ⊔ right F W.radius .positive) + 1
def nominalOuterRadius := sqrt $ 2 * nominalOuterX W
theorem nominalOuterX_gt_radius : W.radius < nominalOuterX W :=
  lt_add_of_le_of_pos le_sup_left one_pos
theorem nominalOuterX_pos : 0 < nominalOuterX W :=
  lt_trans W.radius_pos $ nominalOuterX_gt_radius W
theorem nominalOuterX_gt_pulse : pulseEndRadius F W.radius ≤ nominalOuterX W := by
  unfold nominalOuterX
  grind
theorem nominalOuterX_gt_patch : right F W.radius .positive < nominalOuterX W := by
  unfold nominalOuterX
  grind
theorem nominalOuterRadius_pos : 0 < nominalOuterRadius W :=
  sqrt_pos.2 $ mul_pos two_pos $ nominalOuterX_pos W
theorem nominalOuterRadius_square : nominalOuterRadius W ^ 2 / 2 = nominalOuterX W := by
  grind [nominalOuterRadius, nominalOuterX_pos W]
theorem nominal_patch_before_outer :
    radialRight F W.radius .positive ≤ nominalOuterRadius W :=
  sqrt_le_sqrt $ by linarith [nominalOuterX_gt_patch W]
theorem nominalOuterX_lt_switch : nominalOuterX W < switchRadius F W.radius := by
  have h := radius_strictMono W.radius_pos
  have := h $ endpoint_pos F.data
  have := h $ lt_of_lt_of_le (clock_inside_wait F .positive).2 $ pulseStart_le_endpoint _
  have := h $ show F.endpoint + 1 / 5 < switchStart F.data by grind [switchStart, flattenEnd, releaseStart_gt_flattenEnd F.data, tailStart_gt_release, flattenLength_pos]
  unfold nominalOuterX pulseEndRadius right switchRadius
  simp [radius, exp_add] at *
  have := mul_le_mul_of_nonneg_left (add_one_le_exp $ 1 / 5) $ le_of_lt $ mul_pos W.radius_pos $ exp_pos F.endpoint
  grind [W.controls.Xi_lt_heatJoin W.separated, W.controls.heatJoin_lt_radius, NominalProfile.Xi]
theorem matching_before_window slot {X}
    (hX : X ∈ window F W.radius slot) : W.radius < X := lt_trans (lt_mul_of_one_lt_right W.radius_pos $ one_lt_exp_iff.2 $ lt_trans F.core.holdStart_pos (clock_inside_wait F slot).1) hX.1
theorem nominalPressure_eq : F.axisDatum = pressure
    (clockWeight F.data) (shapeExponent F.data) :=
  F.axisDatum_eq.trans $ axisPressure_eq F.data
def nominalTube :=
  constructedTube (admissible F.data) nominalPressure_eq
    W.axis.natural.profile W.scale_pos W.axis.small W.axis.preparation.sigma_pos
def nominalComplexDomain :=
  parameterDomain $ parameterTube parameterWindow
    $ tubeWidth (admissible F.data) nominalPressure_eq
      W.axis.natural.profile W.scale_pos W.axis.small W.axis.preparation.sigma_pos
theorem nominalComplexDomain_open : IsOpen $ nominalComplexDomain W :=
  (domain (nominalTube W) one_pos).2
def nominalHierarchy :=
  hierarchy (nominalTube W) W.activationTime_pos W.referenceWidth_pos
    W.referenceWidth_small W.kappa F.axisDatum_contDiff W.norm
def nominalParameters :=
  {eta | (0, eta) ∈ carrier W.domain} ∩ Complex.ofReal ⁻¹' nominalComplexDomain W
theorem nominalParameters_open : IsOpen $ nominalParameters W :=
  (W.domain.isOpen.preimage $ by fun_prop).inter
    $ (nominalComplexDomain_open W).preimage Complex.continuous_ofReal
theorem nominalParameters_contains : uIcc1 ⊆ nominalParameters W := fun eta heta ↦
  ⟨domain_contains W le_rfl heta, by simpa using (nominalTube W).real_mem eta heta, NaturalAxisCoefficients.original_interval_interior heta⟩
theorem nominalParameters_domain X (hX : 0 ≤ X) eta
    (heta : eta ∈ nominalParameters W) : (X, eta) ∈ carrier W.domain :=
  ⟨W.controls.admissible_nonnegative _ hX heta.1.1.1.2 heta.1.1.2, heta.1.2⟩
theorem nominalDomain : Domain (nominalParameters W) F.h := ⟨
  nominalParameters_open W,
  fun _ heta hh ↦ (domain (nominalTube W) zero_lt_one).denominator _ heta.2 $ by simpa [ell] using congrArg Complex.ofReal hh⟩
def nominalInner := 4 / W.scale / 4
theorem nominalInner_pos : 0 < nominalInner W := div_pos (div_pos four_pos W.scale_pos) four_pos
def nominalACT :=
  histories W.referenceInput W.activationTime_pos
    W.referenceWidth_pos W.referenceWidth_small W.kappa
    _ F.axisDatum_contDiff
variable {D} (Q : Profiles D)
structure FiniteModification (S : Set ℝ) lo hi : Prop where
  isOpen : IsOpen S
  contains : uIcc1 ⊆ S
  subset : S ⊆ nominalParameters W
  halfPlane : ∀ X, 0 ≤ X → ∀ eta ∈ S, (X, eta) ∈ carrier D
  inner : nominalInner W ≤ lo
  outer : hi ≤ left F W.radius .positive
  pressure0 : pressure0 Q = pressure0 W.profiles
  fields : ∀ p : R2, 0 ≤ p.1 → p.2 ∈ S → p.1 ≤ lo ∨ hi ≤ p.1 →
    f Q p = f W.profiles p ∧ Q.U p = W.profiles.U p
  mass : ∀ eta ∈ S, M Q (nominalOuterX W, eta) = M W.profiles (nominalOuterX W, eta)
open FiniteModification
variable {W Q} {lo hi} (M : FiniteModification W Q S lo hi)
include M
theorem modifiedDomain : Domain S F.h := ⟨
  isOpen M,
  ((nominalDomain W).denominator · $ subset M ·)⟩
theorem modification_before_outer : hi ≤ nominalOuterX W :=
  le_of_lt $ lt_trans (lt_of_le_of_lt M.outer $ left_lt_right _ _ W.radius_pos _)
    $ nominalOuterX_gt_patch W
theorem modified_axial_exterior : Exterior (nominalOuterRadius W) S (baseFields (modifiedDomain M) W.norm Q M.halfPlane).axial := by
  intro eta heta R hR
  have hX : nominalOuterX W ≤ R ^ 2 / 2 := by nlinarith [nominalOuterRadius_square W, nominalOuterRadius_pos W]
  have h0 := le_trans (nominalOuterX_pos W).le hX
  exact (fields M _ h0 heta $ .inr $ le_trans (modification_before_outer M) hX).2.trans (after_pulse_open W (lt_trans W.controls.heatJoin_lt_radius $ lt_of_lt_of_le (nominalOuterX_gt_radius W) hX)
    (nominalParameters_domain W _ h0 eta $ subset M heta) $ le_trans (nominalOuterX_gt_pulse W) hX).1
theorem modified_mass_zero : ∀ eta ∈ S, Q.M (nominalOuterRadius W ^ 2 / 2, eta) = 0 := by
  intro eta heta
  have := le_of_lt $ nominalOuterX_pos W
  rw [nominalOuterRadius_square, mass M eta heta, Profiles.M, primitive, integral_of_le this]
  exact (after_pulse_open W (lt_trans W.controls.heatJoin_lt_radius $ nominalOuterX_gt_radius W)
    (nominalParameters_domain W _ this eta $ subset M heta) $ nominalOuterX_gt_pulse W).2
theorem modified_positive_patch (heta : eta ∈ S) (hR : R ∈ radialWindow F W.radius .positive) :
    Q.U (R ^ 2 / 2, eta) = 0 ∧
    E Q (R ^ 2 / 2, eta) =
      background F.lam (radialAmplitude F W.radius eta) R := by
  have hr := W.radius_pos
  have hx := radial_mem_window _ _ hr _ hR
  have hmatch := matching_before_window W _ hx
  choose hh1 hh2 using heated_fields _ _ hr W.heatCoeff eta hx
  choose hp1 hp2 using fields M (_, _) (by positivity) heta $ .inr $ le_trans M.outer hx.1.le
  use hp2.trans $ (W.controls.physical_after_match $ lt_trans W.controls.heatJoin_lt_radius hmatch).1.trans hh1
  erw [Profiles.E, hp1, ← E_eq_sqrt_f W $ mem_window_pos _ _ hr _ hx, E_extended_after_radius W hmatch, hh2, square_half_power $ lt_trans (radialLeft_pos _ _ hr _) hR.1]
  unfold radialAmplitude background
  grind
def modifiedBaseData : Scheme S F.h W.norm := ⟨modifiedDomain M, W.axis.normalization_pos.ne', _, F.lam_pos, _, _, _, radialLeft_pos _ _ W.radius_pos _, radial_left_lt_right _ _ W.radius_pos _, nominal_patch_before_outer W,
  _,
  modified_axial_exterior M,
  reconstructed_beta_exterior _ 0 _ (nominalOuterRadius_pos W) (modified_axial_exterior M) fun eta heta ↦
    (positiveIntegral_eq_primitive (nominalOuterRadius_pos W) le_rfl fun R hR ↦ mul_eq_zero_of_right _ $ modified_axial_exterior M eta heta R hR).trans $ (baseFields_mass _ _ _ _ (nominalOuterRadius_pos W).le).trans $ modified_mass_zero M eta heta,
  radialAmplitude F W.radius,
  ((xAmplitude_contDiff _ _).mul contDiff_const).contDiffOn,
  fun eta _ ↦ ne_of_gt $ radialAmplitude_pos _ _ eta,
  fun _ he _ hR ↦ (modified_positive_patch  M he hR).1,
  fun _ he _ hR ↦ (baseFields_angular _ _ _ _ W.axis.normalization_pos $ le_of_lt $ lt_trans (radialLeft_pos _ _ W.radius_pos _) hR.1).trans (modified_positive_patch  M he hR).2, 0, 0, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
end AssembledSlowBase
end NavierStokes
end
