import SK198SingleGrid
import SK198SingleOcc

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Leading Erdos366.Transport Erdos366.Layer Erdos366.Flag
open Global366.GainLink.Packet Global366.GainLink
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val) (s : S)
local notation "e₀" => Erdos366.SplitDigits.incl v.val
local notation "Y₀" => listData182 d b v.val e₀
local notation "D₀" => singleData198 d s v.val
local notation "q" => (v.val.resPrime.val:ℝ)

/-- Use the whole restricted occurrence list, not a choice of one slot. -/
abbrev singleOcc198 (u : ℝ) :=
  {i : Occ Y₀ u // blockAt Y₀ u i = (rank182 d (some s)).val}

theorem singleMatch198 {u : ℝ} (hu : 0 < u) (i : singleOcc198 d b p v s u) :
    (∃ z : aligned D₀ u, placeAt Y₀ u i.val = slots D₀ u z ∧
      orderAt Y₀ u i.val = orders D₀ u z) ∧
    rowAt Y₀ u i.val (b.yOrd (.inr s)) = 1 := by
  obtain ⟨g,c,hg,hb,hc,hr,hrow⟩ := occInfo198 d b p v hu i.val
  have he : SlotEnergy.block c = some s :=
    (rank182 d).injective (Fin.ext (hb.symm.trans i.property))
  obtain rfl : c = .inr s := by
    cases c with
    | inl _ => simp [SlotEnergy.block] at he
    | inr j => exact congrArg Sum.inr (Option.some.inj he)
  have hp : 0 < q := by exact_mod_cast v.val.resPrime.property.pos
  have ht : 0 < q^i.val.1.1 * u := by positivity
  obtain ⟨j,hj,ha⟩ := singleExists198 d s v.val g _ ht hc
  let z : aligned D₀ u := ⟨(i.val.1.1,j),ha⟩
  refine ⟨⟨z,Prod.ext rfl ?_,hr.trans ?_⟩,?_⟩
  · exact hg.trans (congrArg (branch182 v.val e₀) hj.symm)
  · have h := (singleOrder198 d s v.val j _ ha).1
    rw [hj] at h
    exact h
  · exact (hrow _).trans (d.form.scalar g _ ht s hc)

theorem singleCover198 {u : ℝ} (hu : 0 < u) (z : aligned D₀ u) :
    ∃ i : singleOcc198 d b p v s u, placeAt Y₀ u i.val = slots D₀ u z := by
  have ha := singleOrder198 d s v.val z.val.2 (q^z.val.1*u) z.property
  have hc : 0 < d.scalar s (singleG198 d s z.val.2) (q^z.val.1*u) := ha.1.symm ▸ ha.2
  obtain ⟨i,hi,hb,_⟩ :=
    occExists198 d b p v hu z.val.1 (singleG198 d s z.val.2) (.inr s) hc
  exact ⟨⟨i,hb⟩,hi⟩

/-- For a singleton block the actual signed cost on its actual rows is
the unshifted contact cost on all active cells. This holds for every
positive input, without any restriction on the signed shifts. -/
theorem singleSigned198 {u : ℝ} (hu : 0 < u)
    [Fintype (singleOcc198 d b p v s u)]
    (c : singleOcc198 d b p v s u → Fin 1 → E)
    (hi : Independent (placeAt Y₀ u ∘ Subtype.val) c)
    (hc : ∀ i k, c i k = rowAt Y₀ u i.val (b.yOrd (.inr s))) :
    signedCost (placeAt Y₀ u ∘ Subtype.val) (orderAt Y₀ u ∘ Subtype.val)
      (LinearEquiv.refl _ _) c 0 =
      cost D₀ (LinearEquiv.refl _ _) 0 u := by
  let := (aligned_finite D₀ u).fintype
  let τ : singleOcc198 d b p v s u → Erdos366.Layer.Slot v.val.resPrime E :=
    placeAt Y₀ u ∘ Subtype.val
  let r : singleOcc198 d b p v s u → ℕ := orderAt Y₀ u ∘ Subtype.val
  have hone : ∀ i k, c i k = 1 := fun i k =>
    (hc i k).trans (singleMatch198 d b p v s hu i).2
  have hiτ : Function.Injective τ := singleInj198 τ c hi hone
  have h1 : ∀ i j, (D₀).b i j = 1 := fun _ _ => by
    simp [Erdos366.Cells.data,Erdos366.Scalar.ones]
  have hiD := Erdos366.Embedding.scalar_injective D₀ h1 u
  choose e hτ hr using fun i => (singleMatch198 d b p v s hu i).1
  have he : Function.Bijective e := by
    constructor
    · intro i j h
      apply hiτ
      exact (hτ i).trans ((congrArg (slots D₀ u) h).trans (hτ j).symm)
    intro z
    obtain ⟨i,hz⟩ := singleCover198 d b p v s hu z
    exact ⟨i, hiD ((hτ i).symm.trans hz)⟩
  refine (Erdos366.Embedding.unit_pairs τ r c hi hone hiτ).trans ?_
  rw [Erdos366.Embedding.cost_pairs D₀ h1]
  let : DecidableEq (singleOcc198 d b p v s u) := Classical.typeDecidableEq _
  unfold Erdos366.Embedding.pairCost
  refine (singlePairs198 τ r (slots D₀ u) (orders D₀ u) (Equiv.ofBijective e he) hτ hr).trans ?_
  congr 1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.singleOcc198
#print axioms Erdos366.Skeleton.Neutral.singleMatch198
#print axioms Erdos366.Skeleton.Neutral.singleCover198
#print axioms Erdos366.Skeleton.Neutral.singleSigned198
