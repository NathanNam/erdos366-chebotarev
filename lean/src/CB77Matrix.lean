import CB77Basic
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

variable {Ω : World Z.series} {I : Sector} {A : Set (Fin d → 𝓞 E)}
    {x : Ω.Val (fun _ => ↥A)} {c lo hi ε U : ℝ} {j : ℕ}

/-- The actual integral transformation used at the leaf. -/
def letter (δ : 𝓞 E) (M : Matrix (Fin d) (Fin d) (𝓞 E))
    (Ω : World Z.series) (x : Ω.Val (fun _ => ↥A)) : Ω.Val (fun _ => Extension d δ) :=
  fun i w => RingGate.vector d δ (M.mulVec (x i w).val)

omit [NumberField E] [IsGalois ℚ E] in
theorem reduced_row (hd : 0 < d) (δ : 𝓞 E) (M : Matrix (Fin d) (Fin d) (𝓞 E))
    (x : Ω.Val (fun _ => ↥A)) (k : Fin d) :
    readAt Ω hd (modO (p^L) δ) k
      (fun i w => extend d δ (modO (p^L)) (letter δ M Ω x i w)) =
    ∑ l : Fin d, (fun i w => modO (p^L) (M k l) * modO (p^L) ((x i w).val l)) := by
  funext i w
  simp only [readAt,letter,extend_vector,read_vector,Function.comp_apply,Matrix.mulVec,
    dotProduct,map_sum,map_mul,Finset.sum_apply]

/-- An integral matrix preserves all the coordinate readings, with no
hypothesis on its determinant. No interval condition on an unmarked leaf. -/
theorem matrix_input [Finite ↥A] (hd : 0 < d) (δ : 𝓞 E) (M : Matrix (Fin d) (Fin d) (𝓞 E))
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hL : J+n-1 ≤ L) (hm : L < m)
    (hU : 0 ≤ U) (hc : 0 < c)
    (size : 0 < j → 0 < lo ∧ (c*hi*Real.exp ε/κ)*U ≤ top v.resPrime n L m)
    (mark : Marked Z ι σ Ω I j c lo hi ε U x) :
    Input Z ι σ hd (modO (p^L) δ) Ω I j n m U (markerBand κ c lo hi ε)
      (fun i w => extend d δ (modO (p^L)) (letter δ M Ω x i w)) := by
  constructor
  · intro _ k
    rw [reduced_row]
    apply World.has_sum
    intro l _
    obtain ⟨ht,hz⟩ := mark.1 l
    let f := fun (_ : Z.ι) (a : 𝓞 E) => modO (p^L) (M k l) * modO (p^L) a
    exact World.has_tap.mpr ⟨ht.map f,hz.map f⟩
  intro pos
  obtain ⟨hl,hb⟩ := size pos
  obtain ⟨hj,hw⟩ := mark.2 pos
  subst j
  have band : IsBand (markerBand κ c lo hi ε) :=
    isBand_Icc (by positivity : 0 < c*lo*Real.exp (-ε)/κ) _
  have fit := within_top band (show markerBand κ c lo hi ε ⊆ Iic (c*hi*Real.exp ε/κ)
    from fun _ h => h.2) hU hb
  refine ⟨band,fit,?_⟩
  obtain ⟨_,_,closed,_⟩ := (theorem_6_8.{0,0} Z).scalars I ι σ 0 hκ hJ hn hJ hL hm band fit
  intro k
  rw [reduced_row]
  apply World.has_sum
  intro l _
  obtain ⟨ht,hz⟩ := mark.1 l
  have jet := (marker_jet (Ω := Ω) (x := x) (ι := ι) (σ := σ)
    hκ hn (by omega) hm band fit l ht hz).mpr (hw l)
  exact (World.has_pull.mp (jet.mono (closed (modO (p^L) (M k l))))).2

end
end Erdos366.MarkerGate
