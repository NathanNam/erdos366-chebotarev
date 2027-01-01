import CA77Finish
namespace Erdos366.MarkerGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField


open Erdos366.DriftGate Erdos366.Gate
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.Fork107
variable {Z : ScaledModel v κ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J d : ℕ}
open Erdos366.CoordinateGate

/-- The actual frequency interval of a single enlarged marker, before
any change of scale. -/
def physical (c lo hi ε : ℝ) := Icc (c*lo*Real.exp (-ε)) (c*hi*Real.exp ε)

theorem rescale {c lo hi ε U : ℝ} (hκ : 0 < κ) :
    (fun r => 0 + rise 0 U (markerBand κ c lo hi ε) (r/κ)) =
    rise 0 U (physical c lo hi ε) := by
  funext r
  have eq : r/κ ∈ markerBand κ c lo hi ε ↔ r ∈ physical c lo hi ε := by
    simp only [markerBand,physical,mem_Icc,div_le_div_iff_of_pos_right hκ]
  rw [zero_add]
  by_cases h : r ∈ physical c lo hi ε
  · rw [rise_of_mem _ _ (eq.mpr h),rise_of_mem _ _ h]
  · rw [rise_of_notMem _ _ (mt eq.mp h),rise_of_notMem _ _ h]

variable {Ω : World Z.series} {I : Sector} {A : Set (Fin d → 𝓞 E)}
    {x : Ω.Val (fun _ => ↥A)} {c lo hi ε U : ℝ}

/-- The branch is the given embedding after the given automorphism.
The input value is the original letter, before the matrix. -/
def observed (Z : ScaledModel v κ) (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (Ω : World Z.series) (x : Ω.Val (fun _ => ↥A)) (k : Fin d) : Ω.Val Z.R :=
  fun i w => Z.sec (branchOf (v := v) ι σ ((x i w).val k)) i

/-- Zero floors for the raw coordinates, and on a selected leaf only
the physical window of the branch evaluation. No quotients appear here. -/
def Marked (Z : ScaledModel v κ) (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (Ω : World Z.series) (I : Sector) (j : ℕ) (c lo hi ε U : ℝ)
    (x : Ω.Val (fun _ => ↥A)) : Prop :=
  (∀ k, Ω.Typed I (X := fun _ => 𝓞 E) (fun i w => (x i w).val k) ∧
    Ω.At (X := fun _ => 𝓞 E) 0 (fun i w => (x i w).val k)) ∧
  (0 < j → j = 1 ∧ ∀ k, Ω.Has (Z.win I .id 0 (rise 0 U (physical c lo hi ε)))
    (observed Z ι σ Ω x k))

omit [IsGalois ℚ E] in
/-- Uniformity in the actual assignment follows from the finite
alphabet, without uniformity over all algebraic integers. -/
theorem branch_uniform [Finite ↥A]
    {φ : ∀ i, ModO E (p^L) →+ Out Z L i}
    (hφ : Label Z (branchOf (v := v) ι σ) L φ) (k : Fin d) :
    ∀ᶠ i in Z.U, ∀ w, Red.mk (p^L) (observed Z ι σ Ω x k i w) =
      φ i (modO (p^L) ((x i w).val k)) := by
  have hu := eventually_all.mpr (fun a : ↥A => label_event hφ (a.val k))
  exact hu.mono fun i h w => (h (x i w)).symm

theorem marker_jet [Finite ↥A] (hκ : 0 < κ) (hn : 1 ≤ n) (hl : n ≤ L) (hm : L < m)
    (hb : IsBand (markerBand κ c lo hi ε))
    (hf : Admissible (markerBand κ c lo hi ε) (top v.resPrime n L m)
      (rise 0 U (markerBand κ c lo hi ε)))
    (k : Fin d) (ht : Ω.Typed I (X := fun _ => 𝓞 E) (fun i w => (x i w).val k))
    (hz : Ω.At (X := fun _ => 𝓞 E) 0 (fun i w => (x i w).val k)) :
    Ω.Has (arithmetic Z I ι σ 0 1 L m (rise 0 U (markerBand κ c lo hi ε)))
      (fun i w => modO (p^L) ((x i w).val k)) ↔
    Ω.Has (Z.win I .id 0 (rise 0 U (physical c lo hi ε))) (observed Z ι σ Ω x k) := by
  let G := branchOf (v := v) ι σ
  obtain ⟨φ,hφ⟩ := (theorem_6_8.{0,0} Z).label G L
  have tap : Ω.Has (Probe.tap (up 0) : Probe Z.series I (fun _ => ModO E (p^L)))
      (fun i w => modO (p^L) ((x i w).val k)) := by
    rw [up_zero]
    exact World.has_tap.mpr ⟨ht.map (fun _ => modO _),hz.map (fun _ => modO _)⟩
  have obs : Ω.Has (Probe.tap (up 0) : Probe Z.series I Z.R) (observed Z ι σ Ω x k) := by
    rw [up_zero]
    exact World.has_tap.mpr ⟨ht.map (fun i a => Z.sec (G a) i),hz.map (fun i a => Z.sec (G a) i)⟩
  have rule := (theorem_6_8.{0,0} Z).first I ι σ 0 φ hφ hκ hn hl hm hb hf Ω _ tap _ obs
    (branch_uniform (Ω := Ω) (x := x) hφ k)
  rw [rescale hκ] at rule
  exact rule

end
end Erdos366.MarkerGate
