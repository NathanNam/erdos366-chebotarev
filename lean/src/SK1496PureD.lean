import SK1496PureB
import SK1496PureC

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


open Finset Module
open Global366.GainLink.Packet

variable (r : Matrix (Padded d) (Coord n S) (𝓞 E))
    (xo : Padded d ≃ Fin (Fintype.card (Padded d)))
    (yo : Coord n S ≃ Fin (Fintype.card (Coord n S)))

variable (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ)
local notation "ord" => pureOrder1496 d xo yo
local notation "M₀" => pureMatrix1496 d r xo yo
local notation "mark" => (fun c : Current d => a+1 ≤ marks242 d (onX d c) g u)
local notation "src" => marked185 M₀ mark
local notation "V₀" => pureLayer d r yo g u (a+1)

omit [IsGalois ℚ E] in
theorem purePivot1496 (hr : rowConditions d r) (m : Fin d.mesh.N)
    (hu : u ∈ Set.Ioo (d.mesh.z m.val) (d.mesh.z (m.val+1))) :
    pivots src = (pivots V₀).map (pureY1496 d xo yo) := by
  symm
  refine Finset.eq_of_subset_of_card_le (pureSubset1496 d r xo yo g u a) ?_
  rw [card_map, pureCard1496 d r xo yo g u a hr m hu]

omit [IsGalois ℚ E] in
theorem pureDiscount1496 (hr : rowConditions d r) (j : Current d) :
    discount212 d.mesh (Fintype.card L) (fun c => marks242 d (onX d c))
      M₀ (ord j) = Sum.elim (fun _ => 0) (pureBeta d r yo) j := by
  have hmid (m : Fin d.mesh.N) :
      (d.mesh.z m.val + d.mesh.z (m.val+1))/2 ∈
      Set.Ioo (d.mesh.z m.val) (d.mesh.z (m.val+1)) := by
    have h := d.mesh.increasing m.isLt.le m.isLt (Nat.lt_succ_self _)
    constructor <;> linarith
  simp only [discount212]
  cases j with
  | inl j =>
    refine sum_eq_zero fun g _ => sum_eq_zero fun m _ => sum_eq_zero fun l _ => ?_
    rw [purePivot1496 d r xo yo g _ l.val hr m (hmid m)]
    refine ite_eq_right ?_
    intro h
    obtain ⟨i,_,he⟩ := mem_map.mp h
    have hh : Sum.inr (yo.symm i) = (Sum.inl j : Current d) := (ord).injective he
    cases hh
  | inr j =>
    refine sum_congr rfl fun g _ => sum_congr rfl fun m _ => sum_congr rfl fun l _ => ?_
    rw [purePivot1496 d r xo yo g _ l.val hr m (hmid m)]
    have ht : ord (.inr j) = pureY1496 d xo yo (yo j) := by
      change _ = ord (.inr (yo.symm (yo j)))
      rw [Equiv.symm_apply_apply]
    simp only [ht, Finset.mem_map']


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.purePivot1496
#print axioms Erdos366.Skeleton.Neutral.pureDiscount1496
