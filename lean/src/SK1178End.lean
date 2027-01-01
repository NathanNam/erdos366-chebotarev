import SK1177End
import SK1177Mass
import SK1177Powers
import SK1169End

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


open Finset Real WindowPrice
open scoped BigOperators
attribute [local instance] Test1162.fx Test1162.nx
set_option maxRecDepth 86000
set_option maxHeartbeats 5400000
variable {K : Type} [Field K] [NumberField K]
  {b₀ : ℕ} {T : Fin b₀ → Test1162 K} {φ : InfinitePlace K → (K →+* ℂ)}
  (W : Partition1162 T φ)

abbrev Ordinary1178 :=
  {z : Σ u, Fin (T u).m // z ∉ Set.range (fun z : Σ a, Fin (W.c a).n × Fin (W.c a).m =>
    (⟨(W.c z.1).page z.2.1, (W.c z.1).col z.2.1 z.2.2⟩ : Σ u, Fin (T u).m))}

def mode1178 (s : Ordinary1178 W) := (W.r s.1.1 s.1.2).isNone

def bound1178 (σ : K →+* ℂ) (s : Ordinary1178 W) :=
  match W.r s.1.1 s.1.2 with
  | none => (0:ℝ)
  | some B => B (InfinitePlace.mk σ)

def band1178 (s : Ordinary1178 W) := (T s.1.1).band s.1.2
def mass1178 (s : Ordinary1178 W) :=
  ((T s.1.1).w s.1.2).cut.I.mass / (band1178 W s).lo

def height1178 (σ : K →+* ℂ) (s : Ordinary1178 W) :=
  sqrt (1 + 𝔼 z, ‖σ (arg1162 (T s.1.1) s.1.2 z)‖ ^ 2)

def temp1178 (σ : K →+* ℂ) (s : Ordinary1178 W) :=
  height1178 W σ s / sqrt ((band1178 W s).hi / (band1178 W s).lo - 1)

theorem active1178 (s : Ordinary1178 W) (h : mode1178 W s = true) :
    full1162 (T s.1.1) s.1.2 := by
  have hp := W.legal s.1.1 s.1.2
  unfold mode1178 at h
  cases he : W.r s.1.1 s.1.2 <;> simp [he] at h hp
  exact hp

theorem passive1178 (hφ : ∀ v, InfinitePlace.mk (φ v) = v)
    (σ : K →+* ℂ) (s : Ordinary1178 W) (h : mode1178 W s ≠ true)
    (z : (T s.1.1).X) :
    ‖σ (arg1162 (T s.1.1) s.1.2 z)‖ ≤ exp (bound1178 W σ s) := by
  have hp := W.legal s.1.1 s.1.2
  unfold mode1178 at h
  unfold bound1178
  cases he : W.r s.1.1 s.1.2 <;> simp [he] at h hp ⊢
  have hq := hp (InfinitePlace.mk σ) z
  have heq (x : K) : ‖φ (InfinitePlace.mk σ) x‖ = ‖σ x‖ := by
    exact congrArg (fun v : InfinitePlace K => v x) (hφ (InfinitePlace.mk σ))
  rw [heq] at hq
  exact hq

theorem heightPos1178 (σ : K →+* ℂ) (s : Ordinary1178 W) : 0 < height1178 W σ s :=
  sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (expect_nonneg fun _ _ => sq_nonneg _))

theorem tempPos1178 (σ : K →+* ℂ) (s : Ordinary1178 W) : 0 < temp1178 W σ s :=
  div_pos (heightPos1178 W σ s) (sqrt_pos.mpr (sub_pos.mpr
    ((one_lt_div (band1178 W s).pos).mpr (band1178 W s).lt)))

theorem priceM1178 (σ : K →+* ℂ) (s : Ordinary1178 W) (C₀ : ℝ) :
    let t := temp1178 W σ s
    let L := sqrt ((height1178 W σ s)^2 + t^2)
    let m := mass1178 W s
    let q := ((T s.1.1).w s.1.2).cut.I.mass / (band1178 W s).hi
    (m * (log L - 1/2 - C₀) - q * log t) + m/2 +
      m * (C₀ + (1 - eulerMascheroniConstant)/2) = modeM1162 (T s.1.1) s.1.2 σ :=
  totalM1177 _ C₀ (band1178 W s).pos (band1178 W s).lt (heightPos1178 W σ s)

theorem priceR1178 (s : Ordinary1178 W) (V C : ℝ) :
    let ω := ((T s.1.1).w s.1.2).cut.I.mass
    let l := (band1178 W s).lo
    let u := (band1178 W s).hi
    (-ω) * (rRate1176 C V 0 / l + (V+C) / u + V * (1/l-1/u)) =
      ω * log 5 / l + ω * (1/l-1/u) * C := by
  intro ω l u
  rw [show rRate1176 C V 0 = -(V+C) - log 5 from rfl]
  ring

theorem clear1178 (V : Finset (FinPlace K))
    (hv : ∀ u i z v, 1 < (v : FinPlace K).abv (arg1162 (T u) i z) → v ∈ V) :
    ∃ c : Ordinary1178 W → K, (∀ s, c s ≠ 0) ∧ (∀ s, IsIntegral ℤ (c s)) ∧
      (∀ s v, v ∉ V → (v : FinPlace K).abv (c s) = 1) ∧
      (∀ s, mode1178 W s = true → c s = 1) ∧
      ∀ s z, IsIntegral ℤ (c s * arg1162 (T s.1.1) s.1.2 z) := by
  choose d hd hs hclear using fun s : Ordinary1178 W =>
    support1169 (arg1162 (T s.1.1) s.1.2) V (hv s.1.1 s.1.2)
  refine ⟨fun s => if mode1178 W s = true then 1 else (d s:K),?_,?_,?_,?_,?_⟩
  · intro s
    dsimp only
    split
    · exact one_ne_zero
    exact_mod_cast hd s
  · intro s
    dsimp only
    split
    · exact isIntegral_one
    exact (d s).property
  · intro s v h
    dsimp only
    split
    · exact map_one _
    exact hs s v h
  · intro s h
    simp [h]
  intro s z
  dsimp only
  split
  · rename_i h
    rw [one_mul]
    exact (active1178 W s h).2 z
  exact hclear s z
def arg1178 (C : Type) (s : Ordinary1178 W) (z : (∀ u, (T u).X) × C) :=
  arg1162 (T s.1.1) s.1.2 (z.1 s.1.1)

theorem rms1178 (C : Type) [Fintype C] [Nonempty C] (σ : K →+* ℂ)
    (s : Ordinary1178 W) :
    (𝔼 z, ‖σ (arg1178 W C s z)‖^2) =
      𝔼 x, ‖σ (arg1162 (T s.1.1) s.1.2 x)‖^2 := by
  unfold arg1178
  rw [← univ_product_univ,expect_product]
  simp only [Fintype.expect_const]
  exact expect_pi_eval (X:=fun u => (T u).X) s.1.1
    (fun x => ‖σ (arg1162 (T s.1.1) s.1.2 x)‖^2)

theorem scale1178 (C : Type) [Fintype C] [Nonempty C] (σ : K →+* ℂ)
    (s : Ordinary1178 W) :
    scale1158 (arg1178 W C) (temp1178 W) σ s =
    sqrt ((height1178 W σ s)^2 + (temp1178 W σ s)^2) := by
  unfold scale1158
  rw [rms1178]
  unfold height1178
  rw [sq_sqrt (add_nonneg zero_le_one (expect_nonneg fun _ _ => sq_nonneg _))]

variable (P₀ : Finset Nat.Primes) (b : ℕ)
    {F X C : Type} [Field F] [Fintype X] [Nonempty X] [Fintype C] [Nonempty C]
    [Nonempty P₀] (w : P₀ → F)
    (hw : ∀ p : P₀, IsPrimitiveRoot (w p) (Erdos366.Noise.gridSize b p.val - 1))
    (split : Ordinary1178 W → X ≃ ((∀ u, (T u).X) × C) × letters996 P₀ b)
    (e : K →+* F) (v : Ordinary1178 W → X → letters996 P₀ b)
    (n : Ordinary1178 W → ℕ)
    (a : ∀ s, Fin (n s) → X → letters996 P₀ b)

open Erdos366.Noise Gauss PowerPrice OAI.NumberTheory.ExtendedRiemannHypothesis

variable [Fintype (Ordinary1178 W)]
    [Fintype (Var X (fun s => keys1177 (mode1178 W s)) → Bool)]

include hw in
theorem partition1178 (hφ : ∀ v, InfinitePlace.mk (φ v) = v)
    (c : Ordinary1178 W → K) (hc : ∀ s, c s ≠ 0) (hi : ∀ s, IsIntegral ℤ (c s))
    (hx : ∀ s z, IsIntegral ℤ (c s * arg1162 (T s.1.1) s.1.2 z))
    (hb : 2 ≤ b) (hsize : b^2 ≤ Nat.card X)
    (env : Env X) (view : View Plane X) (sep : view.Separates)
    (site : Ordinary1178 W → Plane) (hn : ∀ s, mode1178 W s ≠ true → n s ≤ 3)
    (C₀ : ℝ) :
    ∃ R : Rig F X (fun s => keys1177 (mode1178 W s)), R.env = env ∧
      R.coeff = table1177 P₀ b w split e (arg1178 W C) v (mode1178 W) c n a ∧
      (raw1172 R b (by omega) hsize view sep site).Arch e
        (fun σ => mixedRadius1176 (fun s => mode1178 W s = true)
          (radii1177 (arg1178 W C) (temp1178 W) (mode1178 W) c (bound1178 W) σ)
          (mass1178 W) (C₀+1/2) b)
        (fun _ => ∑ s, @ite ℝ (mode1178 W s = true) (Classical.propDecidable _)
          (b * (mass1178 W s / 2 * (1+1/(b:ℝ)^2))) 0) id := by
  have he (s) : IsIntegral ℤ (e (c s)) := (hi s).map e.toIntAlgHom
  have ha (s) (z) (hs : mode1178 W s = true) :
      IsIntegral ℤ (e (arg1178 W C s z)) :=
    ((active1178 W s hs).2 (z.1 s.1.1)).map e.toIntAlgHom
  have hd (s) (z) (_ : mode1178 W s ≠ true) :
      IsIntegral ℤ (e (c s * arg1178 W C s z)) := (hx s (z.1 s.1.1)).map e.toIntAlgHom
  refine ⟨rig1177 P₀ b w split e (arg1178 W C) v (mode1178 W) c n a env hw he ha hd,
    rfl,rfl,?_⟩
  exact arch1177 P₀ b w hw split e (arg1178 W C) v (temp1178 W) (mode1178 W) c n a
    (bound1178 W) he ha hd hb hsize env view sep site (tempPos1178 W) (mass1178 W)
    (fun s _ => div_pos (Sector.mass_pos _) (band1178 W s).pos) hn hc
    (fun σ s hs z => passive1178 W hφ σ s hs (z.1 s.1.1)) C₀

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Ordinary1178
#print axioms Erdos366.Skeleton.Neutral.mode1178
#print axioms Erdos366.Skeleton.Neutral.bound1178
#print axioms Erdos366.Skeleton.Neutral.band1178
#print axioms Erdos366.Skeleton.Neutral.mass1178
#print axioms Erdos366.Skeleton.Neutral.height1178
#print axioms Erdos366.Skeleton.Neutral.temp1178
#print axioms Erdos366.Skeleton.Neutral.active1178
#print axioms Erdos366.Skeleton.Neutral.passive1178
#print axioms Erdos366.Skeleton.Neutral.heightPos1178
#print axioms Erdos366.Skeleton.Neutral.tempPos1178
#print axioms Erdos366.Skeleton.Neutral.priceM1178
#print axioms Erdos366.Skeleton.Neutral.priceR1178
#print axioms Erdos366.Skeleton.Neutral.clear1178
#print axioms Erdos366.Skeleton.Neutral.arg1178
#print axioms Erdos366.Skeleton.Neutral.rms1178
#print axioms Erdos366.Skeleton.Neutral.scale1178
#print axioms Erdos366.Skeleton.Neutral.partition1178
