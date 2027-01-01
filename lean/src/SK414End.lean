import SK414Next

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


open Finset
variable {A K : Type} [CommRing A] [Field K] (v : AbsoluteValue K ℝ)
    (φ : A →+* K) {R : ℝ} {N : ℕ}
    (D : A) (e : Fin (N+1) → A) (r : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)
    (J g : Fin N → A)
set_option maxHeartbeats 7900000

def splits414 (R : ℝ) : Prop :=
  ∀ (i : Fin N) (z d B : K), v z = 1 → d ≠ 0 → v d⁻¹ ≤ R → v B ≤ R →
    φ (debit408 e r t J g i) * B =
      (φ (prefix407 e J i.succ)*z*d) * via414 φ e r t J g i z d B ∧
    v (via414 φ e r t J g i z d B) < 1

theorem paired414 (hv : IsNonarchimedean v) (n : ℕ) (c C : Fin N → A)
    (f : Fin (N+1) → A) (s : Fin (N+1) → Aˣ)
    (hR : 1 ≤ R) (hc : ∀ i, v (φ (c i)) ≤ R) (hC : ∀ i, v (φ (C i)) ≤ R)
    (hr : ∀ j, v (φ (r j)) ≤ R) (hr' : ∀ j, v (φ (↑(r j)⁻¹:A)) ≤ R)
    (hs : ∀ j, v (φ (s j)) ≤ R) (hs' : ∀ j, v (φ (↑(s j)⁻¹:A)) ≤ R)
    (ht : ∀ i, v (φ (t i)) ≤ R) (ht' : ∀ i, v (φ (↑(t i)⁻¹:A)) ≤ R)
    (he : ∀ j, φ (e j) ≠ 0 ∧ max 1 (v (φ D))*v (φ (e j))*R^11 < 1)
    (hf : ∀ j, φ (f j) ≠ 0 ∧ max 1 (v (φ D))*v (φ (f j))*R^11 < 1) :
    let u := common408 n D c C e f r s t
    let k := scalar408 n D c C e f r s t
    (∀ i, v (φ (u i)) = 1) ∧
      splits414 v φ e r t u k R ∧ splits414 v φ f s t u k R := by
  intro u k
  have hp := uniform412 v φ hv D e r t hR hr hr' ht' (fun i => (he i).2)
  have hq := uniform412 v φ hv D f s t hR hs hs' ht' (fun i => (hf i).2)
  obtain ⟨hy,hg⟩ := reserve412 v φ hv n D c C 0 0 0 0 e f r s t hR hc hC hr hr' hs hs' ht'
    (fun i => (he i).2) (fun i => (hf i).2)
  have hu : ∀ i, v (φ (u i)) = 1 := fun i => (hg i).1
  refine ⟨hu,?_,?_⟩
  · intro i z d B hz hd hi hB
    exact next414 v φ D e r t u k i hR (he i.succ).1 hd hu hz
      (hr _) (ht i) hi (hp i).1 (hq i).1 (hy i.succ) (hg i).2.1 (hq i).2.2.2 B hB
  · intro i z d B hz hd hi hB
    have ha := (hg i).2.1
    rw [mul_comm (φ (edge410 e r t i))] at ha
    exact next414 v φ D f s t u k i hR (hf i.succ).1 hd hu hz
      (hs _) (ht i) hi (hq i).1 (hp i).1 (hy i.succ) ha (hp i).2.2.2 B hB

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.splits414
#print axioms Erdos366.Skeleton.Neutral.paired414
