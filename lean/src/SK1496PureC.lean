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
theorem pureLift1496 {v : Fin (Fintype.card (Coord n S)) → E} (hv : v ∈ V₀) :
    ∃ z ∈ src, ∀ j : Coord n S, z (ord (.inr j)) = v (yo j) := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨i,hi,rfl⟩ := h
    let f : Current d → E := Sum.elim
      (fun b => if b = Sum.inl i then 1 else 0) (fun j => (r (.inl i) j : E))
    refine ⟨f ∘ (ord).symm, Submodule.subset_span ?_,?_⟩
    · refine ⟨.inl (.inl i),hi,?_⟩
      intro b
      change (∑ j, f ((ord).symm j) * (M₀ j b : E)) = _
      rw [← (ord).sum_comp, Fintype.sum_sum_type]
      cases b <;> simp [pureMatrix1496, pureBasis, f, RingOfIntegers.coe_eq_algebraMap]
    · intro j
      simp [f]
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ => rfl⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨z,hz,h⟩ := hx
    obtain ⟨w,hw,h'⟩ := hy
    exact ⟨z+w,Submodule.add_mem _ hz hw,fun j => congrArg₂ (· + ·) (h j) (h' j)⟩
  | smul t _ _ hx =>
    obtain ⟨z,hz,h⟩ := hx
    exact ⟨t • z, Submodule.smul_mem _ _ hz, fun j => congrArg (t • ·) (h j)⟩

def pureY1496 : Fin (Fintype.card (Coord n S)) ↪ TestIndex d where
  toFun i := ord (.inr (yo.symm i))
  inj' := fun _ _ h => yo.symm.injective (Sum.inr.inj ((ord).injective h))

omit [IsGalois ℚ E] in
theorem pureSubset1496 :
    (pivots V₀).map (pureY1496 d xo yo) ⊆ pivots src := by
  intro k hk
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hk
  obtain ⟨v,hv,hn,ht⟩ := (mem_filter.mp hj).2
  obtain ⟨z,hz,he⟩ := pureLift1496 d r xo yo g u a hv
  change ord (.inr (yo.symm j)) ∈ _
  refine mem_filter.mpr ⟨mem_univ _, z, hz, ?_, ?_⟩
  · rw [he,Equiv.apply_symm_apply]
    exact hn
  intro k hk
  obtain ⟨i|i,rfl⟩ := (ord).surjective k
  · exact ((pureLt1496 d xo yo _ _).mp hk : False).elim
  rw [he]
  apply ht
  have h : yo (yo.symm j) < yo i := (pureLt1496 d xo yo _ _).mp hk
  simpa only [Equiv.apply_symm_apply] using h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pureLift1496
#print axioms Erdos366.Skeleton.Neutral.pureY1496
#print axioms Erdos366.Skeleton.Neutral.pureSubset1496
