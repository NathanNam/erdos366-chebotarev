import SK664End
import J57PolyMap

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


open Matrix Erdos366.Chain
variable {I D R B : Type} [Fintype D] [DecidableEq D] [CommRing R] [CommRing B]
    (σ : R →+* B) (z : I → B) (d : B) (a c : ℕ → D → B)
    (u : D → B) (ps : Program I D R) {m : ℕ}
set_option maxHeartbeats 4700000
set_option maxRecDepth 17000

def suffix674 (j : ℕ) : D → B :=
  Erdos366.Chain.output σ z d a c u (ps.drop j)

theorem last674 (hl : ps.length = m) : suffix674 σ z d a c u ps m = u := by
  rw [suffix674,← hl,List.drop_length,Erdos366.Chain.output]

theorem step674 (hl : ps.length = m) (j : Fin m) (i : D) :
    (1-d) ∣ suffix674 σ z d a c u ps j.val i -
      (a j.rev.val i + z ((ps[j.val]'(by rw [hl]; exact j.isLt)).1 i) * suffix674 σ z d a c u ps (j.val+1) i) := by
  have hj : j.val < ps.length := by rw [hl]; exact j.isLt
  have hs : (ps.drop (j.val+1)).length = j.rev.val := by
    rw [List.length_drop,hl,Fin.val_rev]
  rw [suffix674,List.drop_eq_getElem_cons hj,Erdos366.Chain.output,hs]
  simp only [Erdos366.Chain.act,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec_diagonal,
    Function.comp_apply,suffix674,add_sub_cancel_left]
  exact dvd_mul_right _ _

def line674 (f : D → I) (A : Matrix D D B) (r : D → B) (i : D) : B :=
  let q := Erdos366.Chain.output σ z d a c u ps
  z (f i) * (q i + (1-d) * (A *ᵥ q) i) + (1-d) * r i

theorem base674 (f : D → I) (A : Matrix D D B) (r : D → B) (i : D) :
    (1-d) ∣ line674 σ z d a c u ps f A r i -
      z (f i) * suffix674 σ z d a c u ps 0 i := by
  refine ⟨z (f i) * (A *ᵥ Erdos366.Chain.output σ z d a c u ps) i + r i,?_⟩
  simp only [line674,suffix674,List.drop_zero]
  ring

theorem lineMap674 {L : Type} [CommRing L] (τ : B →+* L) (f : D → I)
    (A : Matrix D D B) (r : D → B) :
    τ ∘ line674 σ z d a c u ps f A r =
      line674 (τ.comp σ) (τ ∘ z) (τ d) (fun j => τ ∘ a j) (fun j => τ ∘ c j) (τ ∘ u)
        ps f (A.map τ) (τ ∘ r) := by
  have h := output_map τ σ z d a c u ps
  funext i
  simp only [Function.comp_apply,line674,map_add,map_mul,map_sub,map_one,RingHom.map_mulVec]
  rw [← h]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.suffix674
#print axioms Erdos366.Skeleton.Neutral.last674
#print axioms Erdos366.Skeleton.Neutral.step674
#print axioms Erdos366.Skeleton.Neutral.line674
#print axioms Erdos366.Skeleton.Neutral.base674
#print axioms Erdos366.Skeleton.Neutral.lineMap674
