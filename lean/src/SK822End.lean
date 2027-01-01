import SK810End
import SK813End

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


open Real Finset Matrix Erdos366.Register Erdos366.Chain Erdos366.Noise Sensor WindowPrice
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ} (P : Mux K A J D N)
set_option maxHeartbeats 4900000
set_option maxRecDepth 27000

theorem order822 (hi : Function.Injective (fun i => (P.base i).lo))
    (ho : terminal813 P) (j : Fin N) :
    let l := fun i => (P.base i).lo
    let g := fun i => (bandAt (P.base i) j.succ.val).lo
    Function.Injective g ∧ (∀ i k, l i ≤ l k → g i ≤ g k) ∧
    (∀ i k, g i < g k → l i < l k) := by
  intro l g
  have ht (i k) (h : l i < l k) : g i < g k :=
    between813 (show j.succ.val ≤ N from j.isLt) h (ho i k h)
  have hw (i k) (h : l i ≤ l k) : g i ≤ g k := by
    rcases h.eq_or_lt with h' | h'
    · rw [hi h']
    exact (ht i k h').le
  refine ⟨?_,hw,fun i k h => lt_of_not_ge fun e => h.not_ge (hw k i e)⟩
  intro i k h
  rcases lt_trichotomy (l i) (l k) with hl|hl|hl
  · exact ((ht i k hl).ne h).elim
  · exact hi hl
  exact ((ht k i hl).ne h.symm).elim

variable [Fintype D] [DecidableEq D] [Fintype J] [Fintype X]
local notation "I₀" => D ⊕ (Fin N × D)

def rate822 {k : ℕ} (s : Spacing.Data k) (y H Z V : ℝ) :=
  interaction802 s + s.r/2 * log (y^2 + jointConstant*H*y) + s.r * (1 + V - y^2)/(2*Z^2)

theorem select822 {y H B : ℝ} (hy : 0 < y) (hb : 0 ≤ B)
    (hH : B ≤ 2*H) (hr : 4*B ≤ y)
    (hi : Function.Injective (fun i => (P.base i).lo))
    (ho : terminal813 P) (hs : ∀ i k, (P.win i).cut.I = (P.win k).cut.I) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ {h : ℕ}, (h : ℝ) ≤ B →
      ∀ (σ : Fin N → D ≃ Fin (h+1)) (s : Fin N → Spacing.Data (h+1)) (a : Fin N → ℝ),
      (∀ j, 0 < a j) →
      (∀ (j : Fin N) i, P.weight i * ratio (P.base i)^j.val = a j * (s j).p (σ j i)) →
      (∀ (j : Fin N) i, P.weight i * ratio (P.base i)^(j.val+1) = a j * (s j).q (σ j i)) →
      ∃ b : Fin N → Link I₀ D,
        (∀ j i, (b j).e i = Sum.inr (j,i)) ∧
        (∀ j i, (b j).l i = (bandAt (P.base i) j.succ.val).lo) ∧
        (∀ j i, 0 < ((b j).L i i).re ∧ (((b j).L i i).re : ℂ) = (b j).L i i) ∧
        (∀ j i, 0 < ((b j).U i i).re ∧ (((b j).U i i).re : ℂ) = (b j).U i i) ∧
        (∀ j t i, (b j).L t i ≠ 0 → (P.base i).lo ≤ (P.base t).lo) ∧
        ∀ j : Fin N, ∀ f : (J → X) → ℂ,
          tax807 (fun i => P.weight i * ratio (P.base i)^j.val)
            (fun i => P.weight i * ratio (P.base i)^(j.val+1)) (b j) +
          charge746 (b j) (fun x i => (s j).x (f x) (σ j i)) ≤
          a j * rate822 (s j) y H Z (rmean (fun x => ‖f x‖^2)) := by
  obtain ⟨Z,hz,hchoose⟩ := ordered810 (I:=I₀) (D:=D) (X:=J → X) hy hb hH hr
  refine ⟨Z,hz,?_⟩
  intro h hh σ s a ha hp hq
  have hl (j : Fin N) (i k) (he : (P.base i).lo < (P.base k).lo) :
      (s j).p (σ j k) < (s j).p (σ j i) := by
    apply (mul_lt_mul_iff_right₀ (ha j)).mp
    rw [← hp,← hp]
    exact decline813 P ho hs he j.isLt.le
  have hu (j : Fin N) (i k)
      (he : (bandAt (P.base i) j.succ.val).lo < (bandAt (P.base k) j.succ.val).lo) :
      (s j).q (σ j k) < (s j).q (σ j i) := by
    apply (mul_lt_mul_iff_right₀ (ha j)).mp
    rw [← hq,← hq]
    exact decline813 P ho hs ((order822 P hi ho j).2.2 i k he) j.isLt
  choose b he hg hL hU hw hprice using fun j =>
    hchoose hh (σ j) (s j) (div_pos (ha j) (pow_pos hz 2)) (fun i => Sum.inr (j,i))
      (fun i => (P.base i).lo) (fun i => (bandAt (P.base i) j.succ.val).lo)
      (order822 P hi ho j).1 (hl j) (hu j)
  refine ⟨b,fun j i => congrFun (he j) i,fun j i => congrFun (hg j) i,hL,hU,hw,?_⟩
  intro j f
  have eq : Z^2 * (a j / Z^2) = a j := by field_simp
  simpa only [eq,hp,hq,rate822] using hprice j f

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.order822
#print axioms Erdos366.Skeleton.Neutral.rate822
#print axioms Erdos366.Skeleton.Neutral.select822
