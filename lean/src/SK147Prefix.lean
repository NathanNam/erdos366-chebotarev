import SK147Grid
import SK147Ground

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n) (p : Plan d G)

variable {C : Type} [Fintype C] (r : Readings E C G)
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  {W : World Z.series} {u : W.Val (fun _ => r.Ω)}
  (pr : Finset Nat.Primes) (l : ℕ)

/-- At the prefix height all unprimed input coordinates are available.
The floor observations are already primed. -/
theorem baseComponent (hu : W.Sees ((base r pr l).read Z) u)
    (i : Fin r.A) (z : Fin (batch G)) (c : C) :
    W.HasTapMod (.full r.out) (r.floor i) 0 (fun j w => component r i z c (u j w)) ∧
    W.HasTapMod (.full r.out) ((G:ℝ)^250) (modulus pr l)
      (fun j w => component r i z c (u j w)) := by
  rw [base,WindowPrice.Test.read_add,World.sees_sup,groundComponents,seesGrid] at hu
  have hp := hu.1
  rw [WindowPrice.Test.read_add,World.sees_sup,prefixes,seesGrid] at hp
  refine ⟨((seesCell Z _ _).mp (hu.2.2 i z c)).2,?_⟩
  apply World.hasTapMod_pointwise_sum (x := fun α j w => r.mix i α * r.value α z c (u j w))
  intro α _
  exact ((seesCell Z _ _).mp (hp.2.2 α z c)).2.mul_left (r.mix i α)

variable {m r₀ : ℕ} [NeZero m] [NeZero r₀]

theorem prefixFromComponents (I : Sector) (h : r₀ ∣ m) (d H : ℝ)
    (x : C → W.Val (fun _ => 𝓞 E))
    (hx : ∀ c, W.HasTapMod (.full I) d 0 (x c) ∧ W.HasTapMod (.full I) H r₀ (x c)) :
    W.Has (prefixPort (E := E) C Z.series I h d H)
      (fun i w c => modO m (x c i w)) := by
  refine World.has_pull.mpr ⟨World.has_tap.mpr ⟨?_,?_⟩,?_⟩
  · exact World.typed_pi.mpr fun c => (hx c).1.typed.map (fun _ => modO m)
  · exact World.at_pi.mpr fun c =>
      ((hx c).1.dvd (dvd_zero m)).at_mod (hx c).1.typed
  have hc : W.Has (Probe.tap (up H) : Probe Z.series I (fun _ => C → ModO E r₀))
      (fun i w c => modO r₀ (x c i w)) :=
    World.has_tap.mpr ⟨World.typed_pi.mpr fun c => (hx c).2.typed.map (fun _ => modO r₀),
      World.at_pi.mpr fun c => (hx c).2.at_mod (hx c).2.typed⟩
  exact hc.congr (.of_forall fun i => funext fun w => funext fun c =>
    (Jets.reduce_modO h (x c i w)).symm)

omit [NeZero m] [NeZero r₀] in
theorem tupleComponent (m : ℕ) (r : Readings E (Current d) G) (i : Fin r.A)
    (z : Fin (batch G)) (u : r.Ω) (c : Current d) :
    tupleValue d m r i z u c = modO m (component r i z c u) := by
  have h := signalUnit r i z c (fun t => if c = t then 1 else 0) (by
    intro t
    by_cases he : c = t
    · rw [ite_eq_left he,ite_eq_left he]
    · rw [ite_eq_right he,ite_eq_right he])
  exact congrArg (modO m) (congrFun h u)

end
end Erdos366.Skeleton.Neutral
