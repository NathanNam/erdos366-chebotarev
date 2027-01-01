import SK1268End
import SK1182End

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

open Equiv
open scoped BigOperators
variable (U : ∀ i, Win K (signal1256 Q i)) (L : Type)
abbrev other1269 := (∀ i, extras1182 pp i) × rest1267 (piece1268 Q U) L

def peel1269 := (split1182 pp).choose

def order1269 (i : Ordinary1178 Q) :
    sample1254 pp × pool1268 Q U L ≃ ((∀ i, (A i).X) × other1269 Q pp U L) × L :=
  let e := (prodCongr (peel1269 pp) (Equiv.refl (rest1267 (piece1268 Q U) L))).trans
    (prodAssoc _ _ _)
  (split1268 Q pp U L i).trans (prodCongr e (Equiv.refl L))

theorem source1269 (i : Ordinary1178 Q) (z : sample1254 pp × pool1268 Q U L) :
    arg1178 Q (other1269 Q pp U L) i (order1269 Q pp U L i z).1 =
      source1268 Q pp U L i (split1268 Q pp U L i z).1 :=
  congrArg (arg1162 (A i.1.1) i.1.2) ((split1182 pp).choose_spec z.1 i.1.1)

theorem positions1269 (i : Ordinary1178 Q) (z : sample1254 pp × pool1268 Q U L) :
    (order1269 Q pp U L i z).2 = (z.2 i).1 (central1268 Q U i) ∧
    (order1269 Q pp U L i z).1.2.2.2 = (fun k => (z.2 k).2) := ⟨rfl,rfl⟩

theorem nonempty1269 [Nonempty L] : Nonempty (other1269 Q pp U L) :=
  ⟨(fun _ => ⟨Classical.arbitrary _,rfl⟩,Classical.arbitrary _)⟩

theorem moment1269 [Fintype L] [Nonempty L] (σ : K →+* ℂ) (i : Ordinary1178 Q) :
    (𝔼 z : sample1254 pp × pool1268 Q U L,
      ‖σ (arg1178 Q (other1269 Q pp U L) i (order1269 Q pp U L i z).1)‖^2) =
      𝔼 x, ‖σ (arg1162 (A i.1.1) i.1.2 x)‖^2 := by
  let _ : Nonempty (other1269 Q pp U L) := nonempty1269 Q pp U L
  refine (Fintype.expect_equiv (order1269 Q pp U L i) _
    (fun y => ‖σ (arg1178 Q (other1269 Q pp U L) i y.1)‖^2) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ,expect_product]
  simp only [Fintype.expect_const]
  exact rms1178 Q (other1269 Q pp U L) σ i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.other1269
#print axioms Erdos366.Skeleton.Neutral.peel1269
#print axioms Erdos366.Skeleton.Neutral.order1269
#print axioms Erdos366.Skeleton.Neutral.source1269
#print axioms Erdos366.Skeleton.Neutral.positions1269
#print axioms Erdos366.Skeleton.Neutral.nonempty1269
#print axioms Erdos366.Skeleton.Neutral.moment1269
