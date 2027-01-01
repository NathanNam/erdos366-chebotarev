import SK1433End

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


open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open Sensor
variable {n : ℕ} (k : Fin (n+1))
local notation "D" => labels1392 T Q

local notation "I₀" => interval1392 T Q
local notation "at₀" => letter1405 T Q
variable (B : labels1392 T Q → Band)

variable (x y : labels1392 T Q → ℝ) (hx : Function.Injective x) (hy : Function.Injective y)
  (hl : ∀ i j, (interval1392 T Q i).lo < (interval1392 T Q j).lo → x i < x j)
  (hr : ∀ i j, (interval1392 T Q i).hi < (interval1392 T Q j).hi → y i < y j)
variable (b : Fin Q.k) (v : InfinitePlace K)
local notation "mk₀" => (@Sigma.mk (Fin (Modes1162.k Q))
    (fun r => Fin (Block1162.m (Modes1162.block Q r))) b)
local notation "A" => Modes1162.block Q b

theorem inj1434 : Function.Injective mk₀ := by
  intro i j h
  exact eq_of_heq (Sigma.mk.inj h).2

local notation "ret" => retie1430 (Block1162.link A v) (Block1162.left A v) (x ∘ mk₀) (y ∘ mk₀)
  (fun i => Band.lo (I₀ (mk₀ i))) (fun i => Band.hi (I₀ (mk₀ i)))
  (Block1162.inj A v) (Function.Injective.comp hx (inj1434 T Q b)) (Function.Injective.comp hy (inj1434 T Q b))
  (Block1162.lower A v) (Block1162.diag A v) (Block1162.lo A v) (Block1162.hi A v)
  (fun i j => hl (mk₀ i) (mk₀ j)) (fun i j => hr (mk₀ i) (mk₀ j))

def link1434 := Classical.choose ret

local notation "W" => link1434 T Q x y hx hy hl hr b v

theorem price1434 (κ : ℝ) :
    let u := fun i => κ / (I₀ (mk₀ i)).lo
    let w := fun i => κ / (I₀ (mk₀ i)).hi
    (A).sector.mass *
      (charge746 W (fun z i => φ v (arg1162 T ((A).col i) z) - (A).μ v i) +
       tax807 u w W) = price510 T A κ v (φ v) := by
  have h := (Classical.choose_spec ret).2.2.2
  unfold link1434 price510
  dsimp only
  rw [h.1]
  exact congrArg ((A).sector.mass * ·) (congrArg (_ + ·)
    (h.2 (fun z => κ / z) (fun z => κ / z)))

theorem spec1434 :
    (W).l = y ∘ mk₀ ∧
    (∀ i j, (W).L i j ≠ 0 → x (mk₀ j) ≤ x (mk₀ i)) ∧
    (∀ i, 0 < ((W).L i i).re ∧ ((W).L i i).im = 0 ∧
      0 < ((W).U i i).re ∧ ((W).U i i).im = 0) := by
  have h := Classical.choose_spec ret
  exact ⟨h.1,h.2.1,h.2.2.1⟩

variable (fl : ∀ i j, (B i).lo < (B j).lo → x i < x j)
    (fr : ∀ i j, (B i).hi < (B j).hi → y i < y j)

def block1434 : Block1162 (change1433 T Q B) where
  m := (A).m
  pos := (A).pos
  col := (A).col
  sector := (A).sector
  full := (A).full
  μ := (A).μ
  link := fun w => link1434 T Q x y hx hy hl hr b w
  left := fun _ => x ∘ mk₀
  inj := fun _ => hx.comp (inj1434 T Q b)
  lo := by
    intro _ i j h
    erw [hit1433 T Q B (mk₀ i),hit1433 T Q B (mk₀ j)] at h
    exact fl _ _ h
  hi := by
    intro v i j h
    erw [hit1433 T Q B (mk₀ i),hit1433 T Q B (mk₀ j)] at h
    rw [(spec1434 T Q x y hx hy hl hr b v).1]
    exact fr _ _ h
  lower := by
    intro v
    exact (spec1434 T Q x y hx hy hl hr b v).2.1
  diag := by
    intro v
    exact (spec1434 T Q x y hx hy hl hr b v).2.2


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inj1434
#print axioms Erdos366.Skeleton.Neutral.link1434
#print axioms Erdos366.Skeleton.Neutral.price1434
#print axioms Erdos366.Skeleton.Neutral.spec1434
#print axioms Erdos366.Skeleton.Neutral.block1434
