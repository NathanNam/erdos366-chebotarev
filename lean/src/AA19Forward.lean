import X19ModRead

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop Erdos366.Diagonal
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {E : Type} [Field E] [NumberField E] (n d : ℕ)
local notation "p" => v.resPrime.val

/-- The coefficient action at precision n factors through reduction modulo p^n.
Only an eventual equality of representatives is claimed. -/
theorem action_mod {a b : (prism v.resPrime).R E} (h : (p : (prism v.resPrime).R E)^n ∣ a-b) :
    ∀ᶠ i in Z.U, (action Z E n d).rep a i = (action Z E n d).rep b i := by
  have hzero (i : Z.ι) : ((p^n : ℕ) : Over E (T Z n i)) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (Over.l (K := E)) (t_cast Z n i)
  obtain ⟨c,hc⟩ := h
  apply GermRing.eq.mp
  unfold action
  rw [represents,represents,← sub_eq_zero,← map_sub,hc,map_mul,map_pow,map_natCast,
    ← Nat.cast_pow,GermRing.cast_zero hzero,zero_mul]

variable {m : ℕ}

/-- The forward flag needs only an integral matrix representative at this
precision. All inputs use the same finite intersection of large sets. -/
theorem literal_forward_mod (F : Coordinates v.resPrime E m) (M : Matrix (Fin m) (Fin m) (𝓞 E))
    (hM : ∀ i j, (p : (prism v.resPrime).R E)^n ∣
      (LinearMap.toMatrix' F.symm.toLinearMap) i j - (prism v.resPrime).const E (M i j)) :
    ∀ᶠ i in Z.U, ∀ y : Fin m → ModO E (p^n),
      forward Z n d F i (literalVec Z E n m i y) =
        literalVec Z E n m i ((M.map (modO (p^n))).mulVec y) := by
  filter_upwards [eventually_all.mpr (fun j => literal_row Z n d (M j)),
    eventually_all.mpr (fun j => eventually_all.mpr (fun k => action_mod Z n d (hM j k)))]
      with i hi he y
  funext j
  refine Eq.trans ?_ (hi j y)
  exact Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = Finset.univ) fun k _ =>
    congrArg (· * literalVec Z E n m i y k) (he j k)

end
end Erdos366.Cells
