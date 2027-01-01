import SK1267End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

open Gauss PowerPrice Erdos366.Noise
variable (U : ∀ i, Win K (signal1256 Q i)) (L : Type)

abbrev piece1268 (i : Ordinary1178 Q) := ↥(U i).cut.parts
def central1268 (i : Ordinary1178 Q) : piece1268 Q U i :=
  ⟨(U i).cut.J,(U i).cut.mem_parts⟩

abbrev pool1268 := pool1267 (piece1268 Q U) L
abbrev count1268 (i : Ordinary1178 Q) := Fintype.card (piece1268 Q U i)

def part1268 (i : Ordinary1178 Q) (j : Fin (count1268 Q U i))
    (z : sample1254 pp × pool1268 Q U L) : L :=
  (z.2 i).1 ((Fintype.equivFin _).symm j)
def final1268 (i : Ordinary1178 Q) (z : sample1254 pp × pool1268 Q U L) : L := (z.2 i).2 0
def split1268 (i : Ordinary1178 Q) :=
  split1267 (piece1268 Q U) L (sample1254 pp) i (central1268 Q U i)

theorem atMost1268 (i : Ordinary1178 Q) : count1268 Q U i ≤ 3 := by
  simpa only [count1268,piece1268,Fintype.card_coe] using (U i).cut.card_parts_le_three

theorem sum1268 {G : Type} [AddCommMonoid G] (f : L → G) (i : Ordinary1178 Q)
    (z : sample1254 pp × pool1268 Q U L) :
    (∑ j, f (part1268 Q pp U L i j z)) = ∑ j, f ((z.2 i).1 j) :=
  Equiv.sum_comp (Fintype.equivFin (piece1268 Q U i)).symm (fun j => f ((z.2 i).1 j))

theorem active1268 {G : Type} [AddCommMonoid G] (f : L → G) (i : Ordinary1178 Q)
    (h : (U i).cut.J = (U i).cut.I) (z : sample1254 pp × pool1268 Q U L) :
    (∑ j, f (part1268 Q pp U L i j z)) = f (split1268 Q pp U L i z).2 := by
  rw [sum1268]
  have hs (j : piece1268 Q U i) : j = central1268 Q U i := by
    apply Subtype.ext
    have hj := (congrArg (fun s : Finset Sector => j.val ∈ s)
      ((U i).cut.parts_self h)).mp j.property
    exact (Finset.mem_singleton.mp hj).trans h.symm
  rw [Finset.sum_eq_single_of_mem (central1268 Q U i) (mem_univ _)
    (fun j _ ne => (ne (hs j)).elim)]
  rfl

def source1268 (i : Ordinary1178 Q)
    (z : sample1254 pp × rest1267 (piece1268 Q U) L) : K :=
  arg1162 (A i.1.1) i.1.2 ((pp i.1.1).pr (z.1 i.1.1))

theorem cleared1268 (i : Ordinary1178 Q)
    (hx : ∀ z, ((U i).x z:K)/((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (z : sample1254 pp × pool1268 Q U L) :
    denominators1263 Q U i * source1268 Q pp U L i (split1268 Q pp U L i z).1 =
      ((U i).x ((pp i.1.1).pr (z.1 i.1.1)) : K) := by
  have hd : ((U i).d:K) ≠ 0 := by exact_mod_cast (U i).ne
  unfold denominators1263 source1268
  rw [← hx, mul_div_cancel₀ _ hd]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.piece1268
#print axioms Erdos366.Skeleton.Neutral.central1268
#print axioms Erdos366.Skeleton.Neutral.pool1268
#print axioms Erdos366.Skeleton.Neutral.count1268
#print axioms Erdos366.Skeleton.Neutral.part1268
#print axioms Erdos366.Skeleton.Neutral.final1268
#print axioms Erdos366.Skeleton.Neutral.split1268
#print axioms Erdos366.Skeleton.Neutral.atMost1268
#print axioms Erdos366.Skeleton.Neutral.sum1268
#print axioms Erdos366.Skeleton.Neutral.active1268
#print axioms Erdos366.Skeleton.Neutral.source1268
#print axioms Erdos366.Skeleton.Neutral.cleared1268
