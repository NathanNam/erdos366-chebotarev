import S57TapKey
import SK653End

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


open Erdos366.Sim
variable {I D : Type} [Fintype D] [DecidableEq D]
    {bs : List (Erdos366.Chain.Link I D)} {e : D → I}
set_option maxHeartbeats 4200000
set_option maxRecDepth 17000

variable {B : Type}

def assemble662 (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (h : D → B) (y : Fin bs.length → D → B) (i : I) : B :=
  Sum.elim h (fun q : Fin bs.length × D => y q.1 q.2)
    ((Equiv.ofBijective (Erdos366.Affine.label bs e) hb).symm i)

theorem label662 (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (h : D → B) (y : Fin bs.length → D → B) (q : D ⊕ (Fin bs.length × D)) :
    assemble662 hb h y (Erdos366.Affine.label bs e q) =
      Sum.elim h (fun r : Fin bs.length × D => y r.1 r.2) q := by
  have he : (Equiv.ofBijective (Erdos366.Affine.label bs e) hb).symm
      (Erdos366.Affine.label bs e q) = q :=
    (Equiv.ofBijective (Erdos366.Affine.label bs e) hb).symm_apply_apply _
  rw [assemble662,he]

def code662 (bs : List (Erdos366.Chain.Link I D)) (e : D → I)
    (c : I → B) (i : D) : Fin (bs.length+1) → B :=
  Fin.lastCases (c (e i)) (fun j => c (nodeKey bs e j.rev.val i))

def pack662 (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (a : D → Fin (bs.length+1) → B) : I → B :=
  assemble662 hb (fun i => a i (Fin.last bs.length)) (fun j i => a i j.rev.castSucc)

theorem tail662 (c : I → B) (i : D) :
    code662 bs e c i (Fin.last bs.length) = c (e i) := by
  simp only [code662,Fin.lastCases_last]

theorem page662 (c : I → B) (j : Fin bs.length) (i : D) :
    code662 bs e c i j.rev.castSucc = c (nodeKey bs e j.val i) := by
  simp only [code662,Fin.lastCases_castSucc,Fin.rev_rev]

theorem unpack662 (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (a : D → Fin (bs.length+1) → B) :
    code662 bs e (pack662 hb a) = a := by
  funext i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [tail662]
    exact label662 hb _ _ (.inl i)
  · simp only [code662,Fin.lastCases_castSucc,nodeKey,dite_eq_left k.rev.isLt]
    have he := label662 hb (fun i => a i (Fin.last bs.length))
      (fun j i => a i j.rev.castSucc) (.inr (k.rev,i))
    simp only [Erdos366.Affine.label,Sum.elim_inr,Fin.rev_rev] at he
    exact he

theorem bijective662 (hb : Function.Bijective (Erdos366.Affine.label bs e)) :
    Function.Bijective (code662 bs e (B:=B)) := by
  refine ⟨?_,fun a => ⟨pack662 hb a,unpack662 hb a⟩⟩
  intro c d hc
  funext t
  obtain ⟨q,rfl⟩ := (noiseKey_bijective bs e hb).surjective t
  cases q with
  | inl i => simpa only [tail662,noiseKey,Sum.elim_inl] using congrFun (congrFun hc i) (Fin.last bs.length)
  | inr q => simpa only [page662,noiseKey,Sum.elim_inr] using congrFun (congrFun hc q.2) q.1.rev.castSucc

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.assemble662
#print axioms Erdos366.Skeleton.Neutral.label662
#print axioms Erdos366.Skeleton.Neutral.code662
#print axioms Erdos366.Skeleton.Neutral.pack662
#print axioms Erdos366.Skeleton.Neutral.tail662
#print axioms Erdos366.Skeleton.Neutral.page662
#print axioms Erdos366.Skeleton.Neutral.unpack662
#print axioms Erdos366.Skeleton.Neutral.bijective662
