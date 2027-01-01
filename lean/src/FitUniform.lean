import FitComplete
import EnergyOperator

/-! Uniform relative comparison on all columns from the unscaled
presentation. Use compactness at the product of atTop with the unit sphere. -/
namespace Erdos366.GraphFit
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

open Erdos366.DMapCheck Filter
open scoped Topology ComplexConjugate

variable {F : Type} [Field F] [NumberField F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

variable (d : Presentation x y P S L n) {A : Residual F n S} {g : ℕ → Padding d}

def qHex (v : Coord n S → ℂ) : ℝ := dualSquare (unhexCol v)
def qGraph (g : ℕ → Padding d) (τ : F →ₐ[ℚ] ℂ) (t : ℕ) (v : Coord n S → ℂ) :=
  graphSq d (g t) τ (fun j => (t:ℂ)⁻¹ * v j)

theorem qHex_pos (v : Coord n S → ℂ) (hv : v ≠ 0) : 0 < qHex v := by
  have hu : unhexCol v ≠ 0 := by
    intro h
    apply hv
    rw [← hex_unhex v, h]
    funext i
    cases i <;> simp [hexCol,symCol]
  obtain ⟨i,hi⟩ : ∃ i, unhexCol v i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  apply lt_of_lt_of_le _ (dualSquare_ge (unhexCol v))
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i,pow_pos (norm_pos_iff.mpr hi) 2⟩

theorem qHex_cont : Continuous (qHex (n:=n) (S:=S)) := by
  change Continuous (fun v : Coord n S → ℂ => qHex v)
  simp only [qHex,dualSquare_eq,unhex_apply]
  fun_prop

theorem qHex_smul (v : Coord n S → ℂ) (z : ℂ) :
    qHex (z • v) = ‖z‖^2 * qHex v := by
  simp only [qHex,dualSquare_eq,unhex_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (unhexRows i _) z, ← Finset.mul_sum, norm_mul, mul_pow]
  ring

theorem qGraph_smul (τ : F →ₐ[ℚ] ℂ) (t : ℕ) (v : Coord n S → ℂ) (z : ℂ) :
    qGraph d g τ t (z • v) = ‖z‖^2 * qGraph d g τ t v := by
  have aux (f : Coord n S → ℂ) :
      ‖∑ j, f j * ((t:ℂ)⁻¹ * (z * v j))‖^2 =
        ‖z‖^2 * ‖∑ j, f j * ((t:ℂ)⁻¹ * v j)‖^2 := by
    rw [← mul_pow, ← norm_mul, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp only [qGraph,graphSq,Pi.smul_apply,smul_eq_mul,aux]
  simp only [norm_mul,mul_pow,mul_add,Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc]

theorem graph_joint (h : RealizesScale d A g) (τ : F →ₐ[ℚ] ℂ) (v : Coord n S → ℂ) :
    Tendsto (fun z : ℕ × (Coord n S → ℂ) => qGraph d g τ z.1 z.2)
      (atTop ×ˢ 𝓝 v) (𝓝 (limitSq d A τ v)) := by
  let l : Filter (ℕ × (Coord n S → ℂ)) := atTop ×ˢ 𝓝 v
  have hv : Tendsto Prod.snd l (𝓝 v) := tendsto_snd
  have ht : Tendsto Prod.fst l atTop := tendsto_fst
  have hw (j : Coord n S) : Tendsto (fun z => z.2 j) l (𝓝 (v j)) :=
    (continuous_apply j).continuousAt.tendsto.comp hv
  simp only [qGraph,scaled_column,limitSq]
  have hh : Tendsto (fun t : ℕ => (t:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).ofReal
  have h0 : Tendsto (fun z => 2 * (∑ j, ‖(z.1:ℂ)⁻¹ * z.2 j‖^2)) l (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun j _ =>
      (((hh.comp ht).mul (hw j)).norm.pow 2)).const_mul (2:ℝ)
  rw [← zero_add (∑ i, ‖∑ j, A i j τ.toRingHom * v j‖^2)]
  refine Tendsto.add (h0.add (tendsto_finsetSum univ fun i _ => ?_))
    (tendsto_finsetSum _ fun i _ => ?_)
  · exact (tendsto_finsetSum univ fun j _ =>
      ((h.aux i j τ).comp ht).mul (hw j)).norm.pow 2
  · rw [← norm_rate]
    exact ((((h.packet i τ).comp ht).mul (tendsto_finsetSum univ fun j _ =>
      (hw j).const_mul (τ (d.rows.packetRows i j)))).norm.pow 2).const_mul _

def UniformMetric (G : ℕ → Padding d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ τ : F →ₐ[ℚ] ℂ, ∀ w : Coord n S → ℂ,
    |qGraph d G τ t w - qHex w| ≤ ε * qHex w

theorem uniform_metric (h : RealizesScale d A g)
    (he : ∀ τ : F →ₐ[ℚ] ℂ, ∀ v, limitSq d A τ v = qHex v) :
    UniformMetric d g := by
  intro ε hε
  refine eventually_all.mpr fun τ => ?_
  let U := Metric.sphere (0 : Coord n S → ℂ) 1
  have hc : IsCompact U := isCompact_sphere _ _
  have hu : ∀ᶠ t in atTop, ∀ w ∈ U, |qGraph d g τ t w - qHex w| < ε * qHex w := by
    have hevt : ∀ᶠ z : ℕ × (Coord n S → ℂ) in atTop ×ˢ 𝓝ˢ U,
        |qGraph d g τ z.1 z.2 - qHex z.2| < ε * qHex z.2 := by
      rw [hc.prod_nhdsSet_eq_biSup]
      simp only [eventually_iSup]
      intro v hv
      have hv0 : v ≠ 0 := by
        intro e
        simp [U,e] at hv
      have h1 := graph_joint d h τ v
      rw [he] at h1
      have h2 := (qHex_cont (n:=n) (S:=S)).continuousAt (x:=v) |>.tendsto.comp
        (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 v))
      exact ((h1.sub h2).abs.eventually_lt (h2.const_mul ε)
        (by rw [sub_self,abs_zero]; exact mul_pos hε (qHex_pos v hv0)))
    exact hevt.curry.mono fun _ hh => hh.self_of_nhdsSet
  filter_upwards [hu] with t ht
  intro w
  by_cases hw : w = 0
  · subst w
    simp [qGraph,qHex,graphSq,dualSquare,unhex_apply]
  let z : ℂ := (‖w‖:ℂ)⁻¹
  have hz : z ≠ 0 := inv_ne_zero (by exact_mod_cast (norm_ne_zero_iff.mpr hw))
  have hm : z • w ∈ U := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul]
    simp [z,hw]
  have h3 := ht (z • w) hm
  rw [qGraph_smul, qHex_smul, ← mul_sub, abs_mul,abs_of_nonneg (sq_nonneg _),
    mul_left_comm ε] at h3
  exact le_of_lt ((mul_lt_mul_iff_right₀ (pow_pos (norm_pos_iff.mpr hz) 2)).mp h3)

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.uniform_metric
