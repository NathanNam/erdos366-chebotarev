import SK1496PureA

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
theorem pureCard1496 (hr : rowConditions d r) (m : Fin d.mesh.N)
    (hu : u ∈ Set.Ioo (d.mesh.z m.val) (d.mesh.z (m.val+1))) :
    (pivots src).card = (pivots V₀).card := by
  let s := univ.filter (fun i : ↥d.positiveMass => a+1 ≤ counts d.marked i.val g u)
  let R (i : ↥s) (j : Fin (Fintype.card (Coord n S))) := (r (.inl i.val) (yo.symm j) : E)
  let A := {i : ↥d.positiveMass // 0 < counts d.marked i.val g u}
  let f : ↥s → A := fun i => ⟨i.val,(Nat.succ_pos a).trans_le (mem_filter.mp i.property).2⟩
  have hi : LinearIndependent E R := by
    apply projectFree182 R (hr.2 g m u hu) f
    · exact fun i j h => Subtype.ext (congrArg (fun z : A => z.val) h)
    intro x
    exact ⟨yo x,fun i => by simp [R,f]⟩
  have hrange : V₀ = Submodule.span E (Set.range R) := by
    unfold pureLayer
    congr 1
    ext z
    constructor
    · rintro ⟨i,h,rfl⟩
      exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,(mem_filter.mp i.property).2,rfl⟩
  have hc : (pivots V₀).card = finrank E V₀ :=
    orderedRank179 _ (fun j => OrderDual.toDual j) (fun _ _ h => h)
  rw [hc,hrange,finrank_span_eq_card hi,Fintype.card_coe]
  apply (orderedRank179 src (fun j => OrderDual.toDual j) (fun _ _ h => h)).trans
  refine markRank212 M₀ (pureBijective1496 d r xo yo) s (fun i => Sum.inl (Sum.inl i))
    (fun i j h => Sum.inl.inj (Sum.inl.inj h)) _ ?_
  rintro ((i|i)|i) <;> simp [marks242, onX,s]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pureCard1496
