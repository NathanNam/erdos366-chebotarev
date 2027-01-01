import SK1504One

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


open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.PacketFamily
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
  {J : Type} [Fintype J] [Nonempty J]

variable {K N : Type} [Fintype K] [Fintype N] [Nonempty K] [Nonempty N]
  (a : J → Cell1504 G δ tag I t)

omit [IsGalois ℚ E] [Nonempty J] [Nonempty K] [Nonempty N] in
theorem mergeForm1504 (e : J ≃ K ⊕ N)
    (h : productForm1504 (fun k : K => a (e.symm (.inl k))))
    (h' : productForm1504 (fun k : N => a (e.symm (.inr k)))) :
    productForm1504 a := by
  let x := fun i => (a i).X
  let y := fun i => (a i).Y
  let left := fun k : K => a (e.symm (.inl k))
  let right := fun m : N => a (e.symm (.inr m))
  let r := split1504 e x
  let s := split1504 e y
  have hx := splitEnv1504 e x (fun i => (a i).A)
  have hy := splitEnv1504 e y (fun i => (a i).B)
  unfold productForm1504 at h h' ⊢
  have u := transportFormed1504 hx.symm hy.symm (formedIndex1504 e (formedProd1494 h h'))
  have hd : relabel1494 hx.symm ((dsum1494 (leaf1504 left) (leaf1504 right)) ∘ e)
      = leaf1504 a := by
    funext i
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    unfold relabel1494
    rw [Function.comp_apply, e.apply_symm_apply]
    cases j <;> rfl
  have hb : (fun P => (jointBody1494 (productBody1504 (fun k => (left k).body))
      (productBody1504 (fun m => (right m).body)) P).comap s)
        = productBody1504 (fun k => (a k).body) :=
    funext (splitBody1504 e y (fun k => (a k).body))
  have hj : r.symm ∘ Prod.map (back1504 left) (back1504 right) ∘ s = back1504 a := by
    funext w
    apply r.injective
    rw [Function.comp_apply,r.apply_symm_apply]
    rfl
  have hv : (fun w i => Sum.elim (values1504 left w.1) (values1504 right w.2) (e i)) ∘ s =
      values1504 a := by
    funext w i
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    rw [Function.comp_apply,e.apply_symm_apply]
    cases j <;> rfl
  rw [← hd,← hb,← hj,← hv]
  exact u

omit [IsGalois ℚ E] in
theorem manyForm1504 : productForm1504 a := by
  suffices h : ∀ m : ℕ, ∀ (M : Type) [Fintype M] [Nonempty M],
      Fintype.card M = m → ∀ u : M → Cell1504 G δ tag I t, productForm1504 u by
    exact h _ J rfl a
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro M _ _ hc u
    by_cases hs : Subsingleton M
    · exact oneForm1504 u hs
    have hm : 1 < m := hc ▸ lt_of_not_ge (mt Fintype.card_le_one_iff_subsingleton.mp hs)
    let n := m - 1
    have hn : 0 < n := by omega
    let : NeZero n := ⟨hn.ne'⟩
    let e : M ≃ Unit ⊕ Fin n := Fintype.equivOfCardEq (by
      rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,hc]; omega)
    exact mergeForm1504 u e (oneForm1504 _ inferInstance)
      (ih n (by omega) (Fin n) (Fintype.card_fin n) _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mergeForm1504
#print axioms Erdos366.Skeleton.Neutral.manyForm1504
