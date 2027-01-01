import SK412Edge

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
  (φ : A →+* K) {R : ℝ}
set_option maxHeartbeats 6200000

theorem uniform412 (hv : IsNonarchimedean v) {N : ℕ}
    (D : A) (e : Fin (N+1) → A) (r : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)
    (hR : 1 ≤ R) (hr : ∀ j, v (φ (r j)) ≤ R)
    (hr' : ∀ j, v (φ (↑(r j)⁻¹:A)) ≤ R)
    (ht' : ∀ i, v (φ (↑(t i)⁻¹:A)) ≤ R)
    (he : ∀ j, max 1 (v (φ D))*v (φ (e j))*R^11 < 1) (i : Fin N) :
    v (φ (edge410 e r t i)) ≤ v (φ (e i.succ))*R^3 ∧
    v (φ (edge410 e r t i))*R < 1 ∧
    v ((1-φ D)*φ (edge410 e r t i))*R < 1 ∧
    v (1-φ D)*v (φ (e i.succ))*R^11 < 1 := by
  have h : v (φ (edge410 e r t i)) ≤ v (φ (e i.succ))*R^3 :=
    edge412 v φ hR (hr' i.castSucc) (ht' i) (hr i.succ)
  exact ⟨h,small412 v hv hR h (he i.succ)⟩

theorem reserve412 (hv : IsNonarchimedean v) {N : ℕ}
    (n : ℕ) (D : A) (c C H B : Fin N → A) (a b e f : Fin (N+1) → A)
    (r s : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)
    (hR : 1 ≤ R) (hc : ∀ i, v (φ (c i)) ≤ R) (hC : ∀ i, v (φ (C i)) ≤ R)
    (hr : ∀ j, v (φ (r j)) ≤ R) (hr' : ∀ j, v (φ (↑(r j)⁻¹:A)) ≤ R)
    (hs : ∀ j, v (φ (s j)) ≤ R) (hs' : ∀ j, v (φ (↑(s j)⁻¹:A)) ≤ R)
    (ht' : ∀ i, v (φ (↑(t i)⁻¹:A)) ≤ R)
    (he : ∀ j, max 1 (v (φ D))*v (φ (e j))*R^11 < 1)
    (hf : ∀ j, max 1 (v (φ D))*v (φ (f j))*R^11 < 1) :
    let Y := seq381 n D c C H B a b e f r s t
    let J := multiplier407 n D c C H B a b e f r s t
    let g := residue407 n D c C H B a b e f r s t
    (∀ j, v (φ (Y j).x) ≤ R) ∧ ∀ i,
      v (φ (J i)) = 1 ∧
      v (φ (g i)) ≤ v (1-φ D) *
        v (φ (edge410 e r t i)*φ (edge410 f s t i)*φ (Y i.succ).x) ∧
      v (φ (g i))*R < 1 := by
  intro Y J g
  have hp := uniform412 v φ hv D e r t hR hr hr' ht' he
  have hq := uniform412 v φ hv D f s t hR hs hs' ht' hf
  obtain ⟨hy,hg⟩ := all410 n D c C H B a b e f r s t v hv φ hR hc hC
    (fun i => (hp i).2.1) (fun i => (hq i).2.1) (fun i => (hp i).2.2.1)
  refine ⟨hy,fun i => ?_⟩
  have h := hg i
  simp only [join407,map_mul φ] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniform412
#print axioms Erdos366.Skeleton.Neutral.reserve412
