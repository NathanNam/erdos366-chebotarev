import SK1551End
import SK1656Order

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal Finset
set_option maxHeartbeats 940000
set_option maxRecDepth 18000

variable (p₀ : ℕ → ℕ)
omit [IsGalois ℚ E] in
theorem history1690 :
    ∀ᶠ G : ℕ in atTop, ∀ p : ℕ, p.Prime → (G:ℝ)^6 ≤ Real.log p →
    ∀ {cap W : ℝ} (t : List (Move1493Wide d G cap)) (q : Array1497Wide d p₀ t W)
      (α : Fin q.p.A) (j : Fin (G-1)) (m : Move1493Wide d G cap),
      t.reverse[j.val]? = some m →
      (∀ x y, q.p.mix x y = ∏ i, grid1498Wide d t i (q.word x i) (q.word y i)) →
    ∀ (g : Gal(E/ℚ)) (l : ℝ) (a : ℕ),
      key1656 d p₀ t q α j ∈ pivots (jetSubspace d m.M 1 g l a) →
    ∃ (D : 𝓞 E) (k : ℕ) (f : Fin k → Fin q.p.A) (c : Fin k → 𝓞 E),
      k ≤ Count d ∧ (∀ v : PPlace E p, v.val.abv (D:E) = 1) ∧
      (∀ i, key1656 d p₀ t q (f i) < key1656 d p₀ t q α) ∧
      ∀ β, ¬active185 d g l a (q.word β j) →
        D * q.p.mix α β = ∑ i, c i * q.p.mix (f i) β := by
  filter_upwards [localPivot1550 d] with G hpivot p hp hb cap W t q α j m hj hmix g l a pivot
  obtain ⟨D,k,f,c,hk,_,hf,_,unit,eq⟩ :=
    hpivot p hp hb m.M m.size g l a (key1656 d p₀ t q α j) pivot
  let F := fun i => q.word.symm (Function.update (q.word α) j (reserveOrder187 d (f i)))
  refine ⟨D,k,F,c,hk,fun v => unit v 1,?_,?_⟩
  · intro i
    have key (s : Fin (G-1)) :
        key1656 d p₀ t q (F i) s = if s = j then f i else key1656 d p₀ t q α s := by
      by_cases h : s = j <;> simp [key1656,F,h]
    constructor
    · intro s
      rw [key]
      split
      · subst s; exact (hf i).le
      · exact le_rfl
    · intro h
      have bad := h j
      rw [key,ite_eq_left rfl] at bad
      exact (hf i).not_ge bad
  intro β hβ
  let B := fun y s => grid1498Wide d t s (q.word y s) (q.word β s)
  let K := ∏ s ∈ univ.erase j, B α s
  have factor (y : Fin q.p.A) : q.p.mix y β = B y j * ∏ s ∈ univ.erase j, B y s := by
    rw [hmix,mul_prod_erase _ _ (mem_univ j)]
  have he : grid1498Wide d t j = reorder1498 d m.M := by
    simp [grid1498Wide,past1497,hj]
  have hj₀ : q.p.mix α β = m.M (key1656 d p₀ t q α j) (q.word β j) * K := by
    refine (factor α).trans ?_
    dsimp only [B]
    rw [he]
    rfl
  have hj₁ (i) : q.p.mix (F i) β = m.M (f i) (q.word β j) * K := by
    have htail : (∏ s ∈ univ.erase j, B (F i) s) = K := by
      refine prod_congr rfl fun s hs => ?_
      simp [B,F,(mem_erase.mp hs).1]
    have hlead : B (F i) j = m.M (f i) (q.word β j) := by
      simp [B,F,he,reorder1498]
    rw [factor,hlead,htail]
  rw [hj₀,←mul_assoc,eq _ hβ,Finset.sum_mul]
  exact sum_congr rfl fun i _ => by rw [hj₁,mul_assoc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.history1690
