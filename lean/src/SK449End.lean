import SK448End
import SK382End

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


variable {A : Type} [CommRing A] {N m : ℕ}
    (φ : A →+* ℂ) (n : ℕ) (D : A) (ω : ℂ)
    (U : Data382 A N) (a b e f : Fin (N+1) → A)
    (p : Fin N → Fin (2*(m+1)))
local notation "Y" => seq381 n D U.c U.C U.H U.B a b e f U.r U.s U.t
set_option maxHeartbeats 12000000

theorem link449 (i : Fin N) (d : Link295)
    (hc : φ (U.c i) = d.c)
    (hC : φ (U.C i) = star d.c)
    (ht : φ (U.t i) = Real.sqrt (1-‖d.c‖^2))
    (ha : φ (normal381 (U.r i.castSucc) (U.t i) (a i.castSucc)) = d.h)
    (hb : φ (normal381 (U.s i.castSucc) (U.t i) (b i.castSucc)) = d.k)
    (hH : φ (U.H i) = star d.h)
    (hB : φ (U.B i) = star d.k)
    (he : φ (normal381 (U.r i.castSucc) (U.t i) (e i.succ * ↑(U.r i.succ))) = ω^(p i).val * d.a)
    (hf : φ (normal381 (U.s i.castSucc) (U.t i) (f i.succ * ↑(U.s i.succ))) = ω^(p i).val * d.b) :
    map337 φ (Y i.castSucc) = act337 (m:=m) n (φ D) ω d (map337 φ (Y i.succ)) (p i) := by
  unfold seq381
  rw [Fin.reverseInduction_castSucc,layer381,commute337,hc,hC,ht,ha,hb,hH,hB,he,hf,compose448]
  rfl

theorem chain449 (ds : List Link295) (hl : ds.length = N)
    (u v : ℂ)
    (hu : φ (normal381 (U.r (Fin.last N)) 1 (a (Fin.last N))) = u)
    (hv : φ (normal381 (U.s (Fin.last N)) 1 (b (Fin.last N))) = v)
    (hlive : ∀ i : Fin N, let d := ds.get (Fin.cast hl.symm i)
      φ (U.c i) = d.c ∧ φ (U.C i) = star d.c ∧
      φ (U.t i) = (Real.sqrt (1-‖d.c‖^2):ℂ) ∧
      φ (normal381 (U.r i.castSucc) (U.t i) (a i.castSucc)) = d.h ∧
      φ (normal381 (U.s i.castSucc) (U.t i) (b i.castSucc)) = d.k ∧
      φ (U.H i) = star d.h ∧ φ (U.B i) = star d.k ∧
      φ (normal381 (U.r i.castSucc) (U.t i) (e i.succ * ↑(U.r i.succ))) = ω^(p i).val * d.a ∧
      φ (normal381 (U.s i.castSucc) (U.t i) (f i.succ * ↑(U.s i.succ))) = ω^(p i).val * d.b) :
    map337 φ (Y 0) = run337 (m:=m) n (φ D) ω (tail296 u v) ds (fun i => p (Fin.cast hl i)) := by
  refine list448 (m:=m) n (φ D) ω (tail296 u v) ds p (fun j => map337 φ (Y j)) hl ?_ ?_
  · simp only [seq381,Fin.reverseInduction_last,map337,map_zero,hu,hv,tail296]
  · intro i
    obtain ⟨hc,hC,ht,ha,hb,hH,hB,he,hf⟩ := hlive i
    exact link449 (m:=m) φ n D ω U a b e f p i _ hc hC ht ha hb hH hB he hf


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.link449
#print axioms Erdos366.Skeleton.Neutral.chain449
