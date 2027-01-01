import SK1078End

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


open Gauss Erdos366.Noise
variable {A U K : Type} [Finite A] [Finite U] [Field K] [NumberField K]
    {H D : A → Type} {N : A → ℕ} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    [∀ a, Fintype (H a)]
    (W : U → ∀ a, Plan692 (H a) (D a) (N a)) (φ : U → K →+* ℂ)
    (freq : ∀ a, ℕ → D a → ℝ)
set_option maxHeartbeats 2300000
set_option maxRecDepth 75000

theorem bands1079
    (hl : ∀ a (k : Fin (N a+1)) i, 0 < freq a k.val i)
    (κ L : ℝ) :
    ∃ r₀ α : ℝ, 0 < r₀ ∧ 0 ≤ α ∧ L ≤ α ∧
      (∀ a (k : Fin (N a+1)) i, 2*r₀ ≤ freq a k.val i) ∧
      ∀ u a i, |κ * (W u a).ρ i| ≤ α := by
  have hf : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a (k : Fin (N a+1)) i, r < freq a k.val i :=
    eventually_all.mpr fun a => eventually_all.mpr fun k => eventually_all.mpr fun i =>
      (gt_mem_nhds (hl a k i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,h₀⟩ := (hf.and (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)))).exists
  have hr' : 0 < r := h₀
  obtain ⟨α,hα,hd⟩ := ((eventually_ge_atTop (max 0 L)).and
    (eventually_all.mpr fun u => eventually_all.mpr fun a =>
      eventually_all.mpr fun i => eventually_ge_atTop |κ * (W u a).ρ i|)).exists
  exact ⟨r/2,α,half_pos hr',(le_max_left ..).trans hα,(le_max_right ..).trans hα,
    fun a k i => by linarith only [hr a k i],hd⟩

open Erdos366.Chain Erdos366.Noise

omit [NumberField K] in
theorem programs1079
    (hφ : ∀ u, ¬ ComplexEmbedding.IsReal (φ u))
    (B : ∀ a, D a → ℝ)
    (hn : ∀ u a i, (Real.exp ((W u a).ρ ((W u a).e i)) : ℂ) =
      (Real.exp (B a i) : ℂ) * inlet (tail (W u a).p) (W u a).bs i i)
    (R η : ℝ) (hR : 0 ≤ R) (he : 0 < η) :
    ∃ (run : ∀ u a, Run692 K (W u a) (φ u))
      (Z₀ : ∀ _ : U, ∀ a, Matrix (D a) (D a) (MvPolynomial (H a) K)),
    ∀ᶠ M : ℝ in atTop, ∀ u a, fit1068 (W u a) (φ u) (B a) R η M (run u a) (Z₀ u a) := by
  choose run Z₀ hz using fun (u : U) (a : A) =>
    choose1068 (W u a) (φ u) (hφ u) (B a) (hn u a) hR he
  exact ⟨run,Z₀,eventually_all.mpr fun u => eventually_all.mpr fun a => hz u a⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bands1079
#print axioms Erdos366.Skeleton.Neutral.programs1079
