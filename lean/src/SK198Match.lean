import SK182Stage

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


open Erdos366.Layer Erdos366.Flag
variable {p : Nat.Primes} {ι κ : Type} {m : ℕ}

omit [NumberField E] [IsGalois ℚ E] in
theorem determine198 {τ : ι → Erdos366.Layer.Slot p E} {a : ι → Fin m → E}
    (ha : Independent τ a) {i j : ι} (hs : τ i = τ j) (he : a i = a j) : i = j :=
  by
  have h : (⟨i,hs⟩ : {w // τ w = τ j}) = ⟨j,rfl⟩ := (ha j).injective he
  exact congrArg Subtype.val h

theorem matchCost198 [Fintype ι] [Fintype κ] (τ : ι → Erdos366.Layer.Slot p E)
    (σ : κ → Erdos366.Layer.Slot p E) (q : ι → ℕ) (r : κ → ℕ)
    (F : Coordinates p E m) (a : ι → Fin m → E) (b : κ → Fin m → E)
    (ha : Independent τ a) (hb : Independent σ b) (t : Fin m → ℝ)
    (h : ∀ i, ∃ j, τ i = σ j ∧ 0 < r j ∧ q i = r j ∧ a i = b j)
    (k : ∀ j, 0 < r j → ∃ i, τ i = σ j ∧ q i = r j ∧ a i = b j) :
    signedCost τ q F a t = signedCost σ r F b t := by
  choose f hs hp hq hc using h
  let g : ι → {j // 0 < r j} := fun i => ⟨f i,hp i⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j e
      have e' : f i = f j := congrArg Subtype.val e
      exact determine198 ha ((hs i).trans ((congrArg σ e').trans (hs j).symm))
        ((hc i).trans ((congrArg b e').trans (hc j).symm))
    · rintro ⟨j,hj⟩
      obtain ⟨i,hi,_,he⟩ := k j hj
      exact ⟨i,Subtype.ext (determine198 hb ((hs i).symm.trans hi) ((hc i).symm.trans he))⟩
  let e := Equiv.ofBijective g hg
  let z := (Subtype.val : {j // 0 < r j} → κ)
  have hτ : τ = (σ ∘ z) ∘ e := funext hs
  have ho : q = (r ∘ z) ∘ e := funext hq
  have hrow : a = (b ∘ z) ∘ e := funext hc
  conv_lhs => rw [hτ,ho,hrow]
  exact (Erdos366.Transport.signed_reindex e (σ ∘ z) (r ∘ z) F (b ∘ z)
    (Erdos366.GraphLift.positive_free σ r b hb) t).trans
    (Erdos366.GraphLift.signed_positive σ r F b hb t).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.determine198
#print axioms Erdos366.Skeleton.Neutral.matchCost198
