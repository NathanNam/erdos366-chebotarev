import SK1671Splice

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


open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.Action Erdos366
omit [IsGalois ℚ E]
set_option maxRecDepth 9000
set_option maxHeartbeats 690000
variable (v : FinPlace E)

abbrev joint1671 (j : ℕ) (Q : Finset ℕ) :=
  tuples1561 v j × ((q : ↥Q) → (w : PPlace E q.val) → rf186 w.val)

theorem indices1671 (K : Type) [Field K] [NumberField K] (Q : Finset ℕ) :
    Function.Injective (fun i : Σ q : ↥Q, PPlace K q.val => i.2.val) := by
  rintro ⟨q,w⟩ ⟨r,t⟩ he
  have eq : q = r := by
    apply Subtype.ext
    exact w.property.symm.trans
      ((congrArg (fun u : FinPlace K => u.resPrime.val) he).trans t.property)
  subst r
  exact congrArg (Sigma.mk q) (Subtype.ext he)

theorem lift1671 (sp : Split E v.resPrime.val) (j : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q ≠ v.resPrime.val) (y : joint1671 v j Q) :
    ∃ z : 𝓞 E,
      (∀ g, Ideal.Quotient.mk ((Tile.place (branch1561 v g)).asIdeal ^ j) z = y.1 g) ∧
      ∀ q : ↥Q, ∀ w : PPlace E q.val, residueMap w.val z = y.2 q w := by
  obtain ⟨a,ha⟩ := lift1561 v sp j y.1
  let F (g : Gal(E/ℚ)) := Tile.place (branch1561 v g)
  let I := Σ q : ↥Q, PPlace E q.val
  let D (k : I) := k.2.val
  have hD (g : Gal(E/ℚ)) (k : I) : F g ≠ D k := by
    intro h
    apply hQ k.1.val k.1.property
    calc
      _ = (D k).resPrime.val := k.2.property.symm
      _ = (F g).resPrime.val := congrArg (fun u : FinPlace E => u.resPrime.val) h.symm
      _ = _ := congrArg Subtype.val (Tile.place_prime (branch1561 v g))
  obtain ⟨z,hz,hw⟩ := splice1671 F D (apart1561 v sp) (indices1671 E Q) hD j a
    (fun k => y.2 k.1 k.2)
  exact ⟨z,fun g => (hz g).trans (ha g),fun q w => hw ⟨q,w⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joint1671
#print axioms Erdos366.Skeleton.Neutral.indices1671
#print axioms Erdos366.Skeleton.Neutral.lift1671
