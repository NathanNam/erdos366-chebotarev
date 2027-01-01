import SK175Selected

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

open WindowPrice
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

universe u

/-- Level data for Spectral 7.19. The state type at depth k records the
entire test, in particular the choices already made at the earlier levels.
The state and the extension relation are fixed before choosing any prefix.
Admissibility of extensions can depend on the stage, the state, and the
candidate. There is no compactness or finiteness assumption on tests. -/
structure Level187 (G : ℕ) where
  T : ℕ → Type u
  start : T 0
  δ : ∀ k, T k → ℕ → ℝ
  base : ∀ i : Fin G, T i.val → Fin (G^2) → T (i.val + 1)
  step : ∀ i : Fin G, T i.val → Fin (G^2) → T (i.val + 1) → Prop

abbrev Choice187 (D : Level187 G) := Σ i : Fin G, D.T i.val

def Gap187 (D : Level187 G) (s : Choice187 D) (e : ℝ) : Prop :=
  ∀ (j : Fin (G^2)) (t : D.T (s.1.val + 1)), D.step s.1 s.2 j t →
    prefixMean G (D.δ (s.1.val+1) t) ≤
      prefixMean G (D.δ (s.1.val+1) (D.base s.1 s.2 j)) + e

def Bound187 (D : Level187 G) (A : ℝ) : Prop :=
  ∀ k, k ≤ G → ∀ (t : D.T k) (l : Fin (G^40)), |D.δ k t (l.val+1)| ≤ A

def Basal187 (D : Level187 G) (b : ℝ) : Prop :=
  ∀ (i : Fin G) (s : D.T i.val) (j : Fin (G^2)) (l : Fin (G^40)),
    D.δ i.val s (l.val+1) ≤ D.δ (i.val+1) (D.base i s j) (l.val+1) + b

theorem levelMeanMono187 (f g : ℕ → ℝ)
    (h : ∀ l : Fin (G^40), f (l.val+1) ≤ g (l.val+1)) :
    prefixMean G f ≤ prefixMean G g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => h l) (by positivity)

theorem levelMeanConst187 (hG : 0 < G) (c : ℝ) :
    prefixMean G (fun _ => c) = c := by
  have h : (G : ℝ)^40 ≠ 0 := by positivity
  simp only [prefixMean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow]
  rw [mul_comm, mul_div_cancel_right₀ _ h]

theorem levelMeanSub187 (G : ℕ) (f g : ℕ → ℝ) :
    prefixMean G (fun l => f l - g l) = prefixMean G f - prefixMean G g := by
  rw [prefixMean,prefixMean,prefixMean,Finset.sum_sub_distrib,sub_div]

theorem levelMeanAdd187 (G : ℕ) (f g : ℕ → ℝ) :
    prefixMean G (fun l => f l + g l) = prefixMean G f + prefixMean G g := by
  rw [prefixMean,prefixMean,prefixMean,Finset.sum_add_distrib,add_div]

theorem levelMeanAbs187 (hG : 0 < G) (f : ℕ → ℝ) {A : ℝ}
    (h : ∀ l : Fin (G^40), |f (l.val+1)| ≤ A) :
    |prefixMean G f| ≤ A := by
  rw [abs_le]
  exact ⟨(levelMeanConst187 hG (-A)).symm.le.trans
      (levelMeanMono187 _ f (fun l => (abs_le.mp (h l)).1)),
    (levelMeanMono187 f (fun _ => A) (fun l => (abs_le.mp (h l)).2)).trans
      (levelMeanConst187 hG A).le⟩

/-- Averages of signed discrepancies are enough. At every failed
state an admissible extension increases the mean by more than
2A/G. After G failures this contradicts the endpoint bounds. -/
theorem levelSigned187 (D : Level187 G) (hG : 0 < G) {A b : ℝ}
    (hA : ∀ k, k ≤ G → ∀ t : D.T k, |prefixMean G (D.δ k t)| ≤ A)
    (hb : ∀ (i : Fin G) (s : D.T i.val) (j : Fin (G^2)),
      prefixMean G (D.δ i.val s) ≤
        prefixMean G (D.δ (i.val+1) (D.base i s j)) + b) :
    ∃ s : Choice187 D, Gap187 D s (2*A/(G:ℝ) + b) := by
  let r := 2*A/(G:ℝ)
  by_contra hn
  have improve (i : Fin G) (s : D.T i.val) :
      ∃ (j : Fin (G^2)) (t : D.T (i.val+1)), D.step i s j t ∧
        prefixMean G (D.δ i.val s) + r < prefixMean G (D.δ (i.val+1) t) := by
    by_contra! h
    apply hn
    refine ⟨⟨i,s⟩,fun j t ht => ?_⟩
    change prefixMean G (D.δ (i.val+1) t) ≤
      prefixMean G (D.δ (i.val+1) (D.base i s j)) + (r+b)
    linarith only [h j t ht,hb i s j]
  have walk (k : ℕ) (hk : k ≤ G) :
      ∃ t : D.T k, -A + k*r ≤ prefixMean G (D.δ k t) ∧
        (0 < k → -A + k*r < prefixMean G (D.δ k t)) := by
    induction k with
    | zero =>
      refine ⟨D.start,?_,fun h => False.elim (lt_irrefl _ h)⟩
      simpa using (abs_le.mp (hA 0 hk D.start)).1
    | succ k ih =>
      obtain ⟨s,hs,_⟩ := ih (by omega)
      obtain ⟨_,t,_,ht⟩ := improve ⟨k,hk⟩ s
      have he : -A + ((k+1 : ℕ) : ℝ)*r < prefixMean G (D.δ (k+1) t) := by
        change prefixMean G (D.δ k s) + r < prefixMean G (D.δ (k+1) t) at ht
        rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
        exact (add_le_add_left hs r).trans_lt ht
      exact ⟨t,he.le,fun _ => he⟩
  obtain ⟨t,_,ht⟩ := walk G le_rfl
  have hp : (G : ℝ) ≠ 0 := by positivity
  have he : (G:ℝ)*r = 2*A := mul_div_cancel₀ _ hp
  linarith only [ht hG,he,(abs_le.mp (hA G le_rfl t)).2]

/-- Pointwise versions of the discrepancy and basal estimates, as
obtained from 7.18 and the grouped 7.13 comparison, imply selection
at the very same stage simultaneously for all candidates. -/
theorem level187 (D : Level187 G) (hG : 0 < G) {A b : ℝ}
    (hA : Bound187 D A) (hb : Basal187 D b) :
    ∃ s : Choice187 D, Gap187 D s (2*A/(G:ℝ) + b) := by
  apply levelSigned187 D hG
  · exact fun k hk t => levelMeanAbs187 hG _ (hA k hk t)
  · intro i s j
    have h := levelMeanMono187 (G := G) (D.δ i.val s)
      (fun l => D.δ (i.val+1) (D.base i s j) l + b) (hb i s j)
    rwa [levelMeanAdd187 G (D.δ (i.val+1) (D.base i s j)) (fun _ => b),
      levelMeanConst187 hG] at h

theorem levelDifference187 {D : Level187 G} {s : Choice187 D} {e : ℝ}
    (hs : Gap187 D s e) (j : Fin (G^2)) (t : D.T (s.1.val+1))
    (ht : D.step s.1 s.2 j t) :
    prefixMean G (fun l => D.δ (s.1.val+1) t l -
      D.δ (s.1.val+1) (D.base s.1 s.2 j) l) ≤ e := by
  rw [levelMeanSub187 G (D.δ (s.1.val+1) t)
    (D.δ (s.1.val+1) (D.base s.1 s.2 j)),sub_le_iff_le_add]
  exact (hs j t ht).trans_eq (add_comm _ _)

/-- Fix a single test at every positive G before quantifying the
tolerance. For the finitely many exceptional G use the root state. -/
theorem levels187 (D : ∀ G : ℕ, Level187 G) {A b : ℕ → ℝ}
    (hA : ∀ᶠ G in atTop, Bound187 (D G) (A G))
    (hb : ∀ᶠ G in atTop, Basal187 (D G) (b G))
    (hA0 : Tendsto (fun G => A G / (G:ℝ)) atTop (𝓝 0))
    (hb0 : Tendsto b atTop (𝓝 0)) :
    ∃ s : ∀ G : ℕ, 0 < G → Choice187 (D G),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ G in atTop,
        ∀ hG : 0 < G, Gap187 (D G) (s G hG) ε := by
  have existsSel (G : ℕ) (hG : 0 < G) : ∃ s : Choice187 (D G),
      Bound187 (D G) (A G) → Basal187 (D G) (b G) →
        Gap187 (D G) s (2*A G/(G:ℝ) + b G) := by
    by_cases h : Bound187 (D G) (A G) ∧ Basal187 (D G) (b G)
    · obtain ⟨s,hs⟩ := level187 (D G) hG h.1 h.2
      exact ⟨s,fun _ _ => hs⟩
    · exact ⟨⟨⟨0,hG⟩,(D G).start⟩,fun ha hb => (h ⟨ha,hb⟩).elim⟩
  choose s hs using existsSel
  refine ⟨s,fun ε hε => ?_⟩
  have rate : Tendsto (fun G : ℕ => 2*A G/(G:ℝ) + b G) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add,mul_div_assoc] using (hA0.const_mul 2).add hb0
  filter_upwards [hA,hb,rate.eventually (gt_mem_nhds hε)] with G ha hb he
  intro hG j t ht
  exact (hs G hG ha hb j t ht).trans (add_le_add_right he.le _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Choice187
#print axioms Erdos366.Skeleton.Neutral.Gap187
#print axioms Erdos366.Skeleton.Neutral.Bound187
#print axioms Erdos366.Skeleton.Neutral.Basal187
#print axioms Erdos366.Skeleton.Neutral.levelMeanMono187
#print axioms Erdos366.Skeleton.Neutral.levelMeanConst187
#print axioms Erdos366.Skeleton.Neutral.levelMeanSub187
#print axioms Erdos366.Skeleton.Neutral.levelMeanAdd187
#print axioms Erdos366.Skeleton.Neutral.levelMeanAbs187
#print axioms Erdos366.Skeleton.Neutral.levelSigned187
#print axioms Erdos366.Skeleton.Neutral.level187
#print axioms Erdos366.Skeleton.Neutral.levelDifference187
#print axioms Erdos366.Skeleton.Neutral.levels187
#print axioms Erdos366.Skeleton.Neutral.Level187
