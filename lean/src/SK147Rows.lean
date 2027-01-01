import SK146End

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

variable {C D : Type} [Fintype C] [Fintype D]
  (m : ℕ) [NeZero m]

/-- The actual integral row on the finite quotient, with no choice of representatives. -/
def dotMod (f : C → 𝓞 E) : (C → ModO E m) →+ ModO E m where
  toFun x := ∑ c, modO m (f c) * x c
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

omit [NumberField E] [NeZero m] in
theorem dotMod_reduce (f : C → 𝓞 E) (x : C → 𝓞 E) :
    dotMod m f (fun c => modO m (x c)) = modO m (∑ c, f c * x c) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => (map_mul (modO m) (f c) (x c)).symm

variable {ι : Type} {u : Ultrafilter ι} (A : Series u) (I : Sector)
    (M : Matrix D C (𝓞 E)) (h : D → ℝ) (d₀ : ℝ) (hn : (Finset.univ : Finset D).Nonempty)

def rowBlock (hn : (Finset.univ : Finset D).Nonempty) :
    Probe A I (fun _ => C → ModO E m) :=
  Finset.univ.sup' hn fun j =>
    (Probe.tap (up (d₀ + h j)) : Probe A I (fun _ => ModO E m)).pull
      (up d₀) (fun _ => dotMod m (M j))

theorem rowBlockSupply {W : World A} {x : W.Val (fun _ => C → ModO E m)}
    (hfloor : W.Has (Probe.tap (up d₀) : Probe A I _) x)
    (f : D → W.Val (fun _ => 𝓞 E))
    (hrow : ∀ j, W.HasTapMod (.full I) (d₀ + h j) 0 (f j))
    (he : ∀ j i w, dotMod m (M j) (x i w) = modO m (f j i w)) :
    W.Has (rowBlock m A I M h d₀ hn) x := by
  refine World.has_sup'.mpr fun j _ => World.has_pull.mpr ⟨hfloor,?_⟩
  have hr := (hrow j).dvd (dvd_zero m)
  have hm : W.Has (Probe.tap (up (d₀ + h j)) : Probe A I (fun _ => ModO E m))
      (fun i w => modO m (f j i w)) :=
    World.has_tap.mpr ⟨hr.typed.map (fun _ => modO m),hr.at_mod hr.typed⟩
  exact hm.congr (.of_forall fun i => funext fun w => (he j i w).symm)

theorem testNonempty : (Finset.univ : Finset (TestIndex d)).Nonempty := by
  have : Nonempty (Current d) := ⟨.inr (.inl 0)⟩
  exact ⟨⟨0,Fintype.card_pos⟩,Finset.mem_univ _⟩

end
end Erdos366.Skeleton.Neutral
