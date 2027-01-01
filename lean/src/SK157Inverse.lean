import SK156End
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The integral inverse flag recovers every monomial in the symmetric
block. This uses determinant one before passing to any completion. -/
theorem flagInverse {E : Type} [Field E] [NumberField E] (f : Fontaine93.Flag)
    (n : ℕ) (i j : Fin (n+1)) :
    (∑ k : Fin (n+1),
      SymStep.entry n i.val k.val (f.l : 𝓞 E) (-(f.j : 𝓞 E)) (-(f.k : 𝓞 E)) f.i *
      SymStep.entry n k.val j.val (f.i : 𝓞 E) f.j f.k f.l) =
        if i = j then 1 else 0 := by
  have hd : (f.i : 𝓞 E) * f.l - f.j * f.k = 1 := by
    exact_mod_cast f.det
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    SymStep.entry n i.val k (f.l : 𝓞 E) (-(f.j : 𝓞 E)) (-(f.k : 𝓞 E)) f.i *
    SymStep.entry n k j.val (f.i : 𝓞 E) f.j f.k f.l) (n+1),
    SymStep.inverse_sum n i.val j.val (f.l : 𝓞 E) (-(f.j : 𝓞 E)) (-(f.k : 𝓞 E)) f.i
      f.i f.j f.k f.l (Nat.lt_succ_iff.mp i.isLt)
      (by linear_combination hd) (by ring) (by ring) (by linear_combination hd)]
  simp only [Fin.ext_iff]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flagInverse
