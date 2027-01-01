import SK289Quote

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open WindowPrice Asymptotic
attribute [local instance] Cone.costs
variable {K : Type} [Field K] [NumberField K]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)
  {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)

/-- Remove the trial parameter and the final tolerance. The cancellation
uses the same laboratory at both temperatures. -/
theorem pass289 (hs : S.Valid) (v₀ : FinPlace K) (V : Finset (FinPlace K))
    {κ : ℝ} (hk : 0 < κ) (C : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ (g : ∀ v, Z.Z v κ → ℝ),
      (∀ v ∈ V, Mean.Bdd (g v)) →
      (∀ v ∈ V, ∀ z, const Z.U (g v z) ≤
        cold289 Z P T 0 0 - warm289 Z P T z) →
      (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤ C + ε) :
    (∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0) + P.dues κ v)) ≤ C := by
  have eq (a b c : ℝ) : a - (b-c) = a-b+c := by ring
  let g := fun v (z : Z.Z v κ) => P.cost (Z.coldLab v₀) 0 - (P.cost (Z.thermalLab hk z) 0 - P.dues κ v)
  have hl : Continuous (fun ε : ℝ => ∑ v ∈ V, v.place.weight * (Z.mean v κ (g v)-ε)) := by
    fun_prop
  have hr : Continuous (fun ε : ℝ => C+ε) := by fun_prop
  have hl' := (hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hr' := (hr.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [sub_zero,add_zero] at hl' hr'
  suffices (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤ C by
    simp only [g, Mean.sub, Mean.const] at this
    simpa only [eq] using this
  apply le_of_tendsto_of_tendsto hl' hr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  have hi : Tracks (fun T => cold289 Z P T 0 0 -
      (show Asymptotic Z.U from P.baseline 1 T (Z.coldLab v₀) (fun k => Z.b k)))
      (P.cost (Z.coldLab v₀) 0) := by
    simpa [Mux.correction] using ice289 Z P hs v₀ 0 0
  obtain ⟨T,hT,hc,hw⟩ := ((h ε he).and
    ((hi _ (half_pos he)).and
      (V.eventually_all.mpr (fun v _ => melt289 Z P hs v₀ v hk (half_pos he))))).exists
  have hp := hT (fun v z => g v z - ε)
    (fun v _ => by
      have := bose
      have := profiles
      obtain ⟨M,hM⟩ := (WindowPrice.sensorFormula P).2 v κ 0
      have hb : Mean.Bdd (fun z : Z.Z v κ => P.cost (Z.thermalLab hk z) 0) := ⟨M,fun _ => hM _⟩
      exact ((Mean.Bdd.const _).sub (hb.sub (.const _))).sub (.const _))
    (fun v hv z => (hc.diff (hw v hv z)).lower)
  simpa only [Mean.sub,Mean.const] using hp


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pass289
