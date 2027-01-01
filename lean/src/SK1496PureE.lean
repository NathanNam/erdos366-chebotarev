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

local notation "ord" => pureOrder1496 d xo yo
local notation "M₀" => pureMatrix1496 d r xo yo

omit [IsGalois ℚ E] in
theorem pureHeights1496 {H cap : ℝ} (hp : 0 ≤ H) (hH : H ≤ cap)
    (t : Coord n S → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ H)
    (hm : ∀ i j, yo i < yo j → t j ≤ t i) :
    let h : Current d → ℝ := Sum.elim (fun _ => H) t
    Antitone (h ∘ (ord).symm) ∧ ∀ i, 0 ≤ (h ∘ (ord).symm) i ∧ (h ∘ (ord).symm) i ≤ cap := by
  intro h
  have ha : ∀ i j, pureBefore d xo yo i j → h j ≤ h i := by
    rintro (i|i) (j|j) hij
    · exact le_rfl
    · exact (ht j).2
    · exact (hij : False).elim
    · exact hm i j hij
  constructor
  · intro i j hij
    rcases hij.eq_or_lt with rfl|hlt
    · exact le_rfl
    · exact ha _ _ ((pureLtSymm1496 d xo yo i j).mp hlt)
  intro i
  simp only [Function.comp_apply]
  cases (ord).symm i with
  | inl i => exact ⟨hp,hH⟩
  | inr i => exact ⟨(ht i).1,(ht i).2.trans hH⟩

omit [IsGalois ℚ E] in
theorem pureIncrement1496 (p : Plan d G) (sys : WindowPrice.System E)
    (pr : Finset Nat.Primes) (l : ℕ) (h : Current d → ℝ) :
    increment (first d p) sys pr l M₀ (h ∘ (ord).symm) =
      increment (first d p) sys pr l (pureBasis d r) h := by
  have h₁ : extension (first d p) M₀ (h ∘ (ord).symm) =
      extension (first d p) (pureBasis d r) h := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    exact (ord).symm.sum_comp (fun j => WindowPrice.Test.tap
      (literal (first d p) a b (pureBasis d r j)) ((first d p).floor a + h j))
  unfold increment
  rw [h₁]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pureHeights1496
#print axioms Erdos366.Skeleton.Neutral.pureIncrement1496
