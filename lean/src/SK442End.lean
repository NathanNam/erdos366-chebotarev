import SK441End
import SK432End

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


open Gauss PowerPrice Finset
variable {F : Type} [Field F] {N : ℕ}
set_option maxHeartbeats 11000000
set_option maxRecDepth 15000

structure Frame442 (F : Type) [Field F] (N : ℕ) where
  c : Fin N → F
  C : Fin N → F
  r : Fin (N+1) → Fˣ
  s : Fin (N+1) → Fˣ
  t : Fin N → Fˣ

variable (W : Frame442 F N)

def ratio442 (r : Fin (N+1) → Fˣ) (t : Fin N → Fˣ) (j : Fin N) : F :=
  ((↑((r j.castSucc * t j)⁻¹) : F))

def pool442 : Finset F :=
  (Finset.univ.biUnion fun j : Fin N =>
    {W.c j, W.C j, (W.t j : F), (↑(W.t j)⁻¹ : F), ratio442 W.r W.t j, ratio442 W.s W.t j}) ∪
  (Finset.univ.biUnion fun j : Fin (N+1) =>
    {(W.r j : F), (↑(W.r j)⁻¹ : F), (W.s j : F), (↑(W.s j)⁻¹ : F)})

variable {K X J : Type} [Field K] {A : Env X} (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
local notation "U₀" => noise298 P b
local notation "U₁" => unitSet302 U₀
local notation "V₀" => aux342 P b F

def build442 (B H : Fin N → V₀) : Data382 V₀ N where
  c j := MvPolynomial.C (W.c j)
  C j := MvPolynomial.C (W.C j)
  H j := MvPolynomial.C (ratio442 W.r W.t j) * H j
  B j := MvPolynomial.C (ratio442 W.s W.t j) * B j
  r j := Units.map MvPolynomial.C.toMonoidHom (W.r j)
  s j := Units.map MvPolynomial.C.toMonoidHom (W.s j)
  t j := Units.map MvPolynomial.C.toMonoidHom (W.t j)

theorem frame442 [CharZero F] [Algebra.IsAlgebraic ℚ F] :
    ∃ d : F, d ≠ 0 ∧ ∀ b : ℝ,
      ∀ (B H : Fin N → MvPolynomial (↥(unitSet302 (noise298 P b)) ⊕
          ↥(unitSet302 (noise298 P b))) F),
        (∀ j, B j ∈ intPoly _ F) → (∀ j, H j ∈ intPoly _ F) →
        fixed417 P b d (build442 W P b
          (fun j => MvPolynomial.rename (corner400 (noise298 P b)) (B j))
          (fun j => MvPolynomial.rename (corner400 (noise298 P b)) (H j))) := by
  obtain ⟨d,hd,h⟩ := family441 (pool442 W)
  refine ⟨d,hd,?_⟩
  intro b B H hB hH
  have hc (a : F) (ha : a ∈ pool442 W) :
      cleared416 (noise298 P b) d (MvPolynomial.C a) := by
    simpa only [map_one,mul_one] using (h a ha (noise298 P b) 1 (one_mem _))
  constructor
  · intro j
    have hm {a : F} (ha : a ∈ ({W.c j, W.C j, (W.t j : F), (↑(W.t j)⁻¹ : F),
        ratio442 W.r W.t j, ratio442 W.s W.t j} : Finset F)) : a ∈ pool442 W :=
      mem_union_left _ (mem_biUnion.mpr ⟨j,mem_univ _,ha⟩)
    exact ⟨hc _ (hm (by simp)),hc _ (hm (by simp)),
      h _ (hm (by simp)) (noise298 P b) (H j) (hH j),
      h _ (hm (by simp)) (noise298 P b) (B j) (hB j),
      hc _ (hm (by simp)),hc _ (hm (by simp))⟩
  · intro j
    have hm {a : F} (ha : a ∈ ({(W.r j : F), (↑(W.r j)⁻¹ : F),
        (W.s j : F), (↑(W.s j)⁻¹ : F)} : Finset F)) : a ∈ pool442 W :=
      mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,ha⟩)
    exact ⟨hc _ (hm (by simp)),hc _ (hm (by simp)),
      hc _ (hm (by simp)),hc _ (hm (by simp))⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Frame442
#print axioms Erdos366.Skeleton.Neutral.ratio442
#print axioms Erdos366.Skeleton.Neutral.pool442
#print axioms Erdos366.Skeleton.Neutral.build442
#print axioms Erdos366.Skeleton.Neutral.frame442
