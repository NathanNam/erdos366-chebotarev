import SK1260End
import SK1176States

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


open Finset Real Gauss PowerPrice
open scoped BigOperators
set_option maxHeartbeats 3600000
set_option maxRecDepth 46000

def pick1261 (d : Bool) : Fin 3 → keys1177 d :=
  match d with
  | true => fun i => decide (i = 2)
  | false => id

def start1261 (l u δ : ℝ) (d : Bool) :=
  choose1177 (fun i => l + if i then u else 0) (![l,l+δ,l+u] : Fin 3 → ℝ) d

def expShift1261 (d : Bool) (κ δ V : ℝ) := if d then 0 else δ + κ*V
def baseShift1261 (d : Bool) (κ C₀ L V c : ℝ) :=
  κ * (if d then C₀+1/2-log L else -(V+c)-log 5)
def tailShift1261 (d : Bool) (κ t V c : ℝ) :=
  κ * (if d then log t else V+c)

theorem base1261 (d : Bool) (l u δ : ℝ) :
    (fun j => start1261 l u δ d (pick1261 d j)) =
      ![l,l+(if d then 0 else δ),l+u] ∧
    (d = true → pick1261 d 1 = pick1261 d 0) := by
  cases d <;> constructor
  · funext j
    fin_cases j <;> rfl
  · simp
  · funext j
    fin_cases j <;> simp [start1261,pick1261,choose1177]
  · exact fun _ => rfl

theorem change1261 (d : Bool) (l u δ κ C₀ L t V c : ℝ) :
    let r := choose1177 (fun i => -log L + if i then log t else 0) (rRate1176 c V) d
    let a := l + baseShift1261 d κ C₀ L V c
    let b := u + tailShift1261 d κ t V c
    (fun j => start1261 l u δ d (pick1261 d j) +
      κ * (if d then C₀+1/2 + r (pick1261 d j) else r (pick1261 d j))) =
      ![a,a+expShift1261 d κ δ V,a+b] := by
  cases d <;> intro r a b <;> funext j <;> fin_cases j <;>
    simp [a,b,r,start1261,baseShift1261,tailShift1261,expShift1261,pick1261,
      choose1177,rRate1176] <;> ring_nf <;> simp

variable {K A J : Type} [Field K] [Fintype A]
    (x : J → A → K) (t : (K →+* ℂ) → J → ℝ) (m : J → Bool)
    (c : J → K) (V : (K →+* ℂ) → J → ℝ) (l u : J → ℝ)
    (δ κ C₀ : ℝ)

theorem radii1261 (σ : K →+* ℂ) (i : J) :
    let w := shifted1176 (fun i => start1261 (l i) (u i) δ (m i))
      (radii1177 x t m c V σ) (C₀+1/2) κ (fun i => m i = true)
    let a := l i + baseShift1261 (m i) κ C₀ (scale1158 x t σ i) (V σ i) (log ‖σ (c i)‖)
    let b := u i + tailShift1261 (m i) κ (t σ i) (V σ i) (log ‖σ (c i)‖)
    (fun j => w i (pick1261 (m i) j)) = ![a,a+expShift1261 (m i) κ δ (V σ i),a+b] := by
  have hh := change1261 (m i) (l i) (u i) δ κ C₀ (scale1158 x t σ i) (t σ i) (V σ i)
    (log ‖σ (c i)‖)
  by_cases h : m i = true
  · simpa only [shifted1176,ite_eq_left h] using! hh
  · simpa only [shifted1176,ite_eq_right h] using! hh

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pick1261
#print axioms Erdos366.Skeleton.Neutral.start1261
#print axioms Erdos366.Skeleton.Neutral.expShift1261
#print axioms Erdos366.Skeleton.Neutral.baseShift1261
#print axioms Erdos366.Skeleton.Neutral.tailShift1261
#print axioms Erdos366.Skeleton.Neutral.base1261
#print axioms Erdos366.Skeleton.Neutral.change1261
#print axioms Erdos366.Skeleton.Neutral.radii1261
