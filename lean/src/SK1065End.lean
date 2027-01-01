import SK1064End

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


open Matrix Real Finset Sensor Profile ScaledModel Erdos366.Chain
variable {K D R I : Type} [Field K] [NumberField K] {v : FinPlace K}
    [Fintype D] [DecidableEq D] [CommRing R]
    {κ : ℝ} {L : ScaledModel v κ}
    {X : L.ι → Type} {N : ℕ} {ps : Program I D R}
    (f : R →+* L.B) (z : L.I → I → L.B) (t : L.I → L.B)
    (x y : Fin N → D → ∀ j, X j → L.B)
    (u : D → ∀ j, X j → L.B)
set_option maxHeartbeats 1300000
set_option maxRecDepth 44000

section
def corrected1065 (e : D → I) (B : Matrix D D R) (r : D → MvPolynomial I R)
    (i : D) (j : L.ι) (a : X j) :=
  line674 f (z j.1) (t j.1)
    (backward1057 (fun k q => x k q j a)) (backward1057 (fun k q => y k q j a))
    (fun q => u q j a) ps e (B.map f) (MvPolynomial.eval₂ f (z j.1) ∘ r) i
end
open Real Finset Sensor Profile Erdos366.Chain
variable
    {bs : List (Link I D)} {e : D → I}
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
set_option maxHeartbeats 1100000
set_option maxRecDepth 33000

open Matrix MvPolynomial Gauss OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {F : Type} [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {ι : K →+* F} {S : Gauss.System ι}
    (Z : Gauss.Zoom S) (p : FinPlace K)
local notation "f₀" => S.arena.emb.comp ι
variable [Fintype I] {ρ : I → ℝ} {T : Matrix D D ℂ} {φ : K →+* ℂ} {a : ℝ}


variable [IsAlgClosed F]
theorem contains1065 (u₀ : ℝ) {G : ℝ} (hg : 2*(max 0 u₀+1) < G)
    (l w : Fin (bs.length+1) → D → ℝ)
    (hl : ∀ j : Fin bs.length, (bs.get j).l = l j.succ)
    (hw : ∀ k i, G ≤ w k i)
    (ho : ∀ k i j, l k i < l k j → w k i + G ≤ w k j)
    (B : Matrix D D K) (r : D → MvPolynomial I K)
    (hB : Erdos366.Head.ordered (l 0) B) (hr : ∀ i, constantCoeff (r i) = 0) :
    let L₀ := Z.coldLab p
    let z₀ : L₀.I → I → L₀.B := fun j => data1056 hb Z w u₀ j ∘ some
    let t₀ : L₀.I → L₀.B := fun j => data1056 hb Z w u₀ j none
    ∀ (X₀ : L₀.ι → Type) (x₀ y₀ : Fin N → D → ∀ j, X₀ j → L₀.B)
      (n₀ : D → ∀ j, X₀ j → L₀.B) (qs : Program I D K)
      (d : D → L₀.ι → ℕ) (site : Plane),
    let out := result1058 (L:=L₀) (X:=X₀) (ps:=qs) f₀ z₀ t₀ x₀ y₀ n₀
    let new := corrected1065 (L:=L₀) (X:=X₀) (ps:=qs) f₀ z₀ t₀ x₀ y₀ n₀ e B r
    ∀ᶠ m in L₀.u, ∀ a : LocalModel.ι L₀.B,
    let j : L₀.ι := (m,a)
    ∑ i, (finite991 (L₀.series.lab j) (new i j) (d i j)).atSite site ≤
    ∑ i, (finite991 (L₀.series.lab j) (fun s => z₀ m (e i) * out i j s) (∑ k, d k j)).atSite site := by
  intro L₀ z₀ t₀ X₀ x₀ y₀ n₀ qs d site out new
  filter_upwards [head1063 hb Z p u₀ hg l w hl hw ho B r hB hr] with m hm a j
  obtain ⟨T,b,hT,hu,he⟩ := hm
  exact affine1062 (L₀.series.lab j) T b hT hu (fun i s => z₀ m (e i) * out i j s)
    (fun i => new i j) (fun s => he (backward1057 fun k q => x₀ k q j s)
      (backward1057 fun k q => y₀ k q j s) (fun q => n₀ q j s) qs)
    (fun i => d i j) site

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.corrected1065
#print axioms Erdos366.Skeleton.Neutral.contains1065
