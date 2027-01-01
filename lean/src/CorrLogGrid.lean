import CorrGrid
import CorrDirectLog
import CorrFarGrid

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M : ℕ} {D : Mesh} {i j : ℕ}

def regular (p : ℝ → ℝ) := ∫ t in Set.Ioi (0:ℝ), logReg p t
def reflected (p : ℝ → ℝ) := ∫ t in Set.Ioi (0:ℝ), logRef p t

theorem log_grid (D : Mesh) (x y : ℕ → ℝ) :
    IntegrableOn (logReg (corr D x y)) (Set.Ioi 0) ∧
    IntegrableOn (logRef (corr D x y)) (Set.Ioi 0) ∧
    regular (corr D x y) = gridSum (fun a b => -(J a b)) D x y ∧
    reflected (corr D x y) = gridSum (fun a b => -(Jplus a b)) D x y := by
  have h := eval_direct D x y
  have k := eval_ref D x y
  have l := reg_log _ h.1
  have m := ref_log _ k.1
  exact ⟨l.1,m.1,l.2.trans h.2,m.2.trans k.2⟩

theorem reflected_grid (D : Mesh) (x y : ℕ → ℝ) :
    reflected (corr D x y) + reflected (corr D y x) = 4 * mirror D x y := by
  rw [(log_grid D x y).2.2.2,(log_grid D y x).2.2.2,far_grid]

def contribution (p r q s : ℝ → ℝ) :=
  (regular p + regular r) / 2 -
    (Real.eulerMascheroniConstant + Real.log (2*Real.pi)) * p 1 -
    (reflected q + reflected s) / 2

def physical (X Y : Profile ℕ) (a b : ℕ) (u : ℝ) :=
  ∫ t in Set.Ioi (0:ℝ), (X a (1/t):ℝ) * (Y b (u/t):ℝ)

def physicalArch (M : ℕ) (X Y : Profile ℕ) :=
  avg M fun a => contribution (physical X Y a a) (physical Y X a a)
    (physical X Y (M-a) a) (physical Y X a (M-a))

theorem reg_eq {p q : ℝ → ℝ} (h : ∀ u, 0 < u → p u = q u) :
    logReg p = logReg q := by
  ext t
  unfold logReg
  rw [h 1 zero_lt_one,h _ (Real.exp_pos _)]

theorem ref_eq {p q : ℝ → ℝ} (h : ∀ u, 0 < u → p u = q u) :
    logRef p = logRef q := by
  ext t
  unfold logRef
  rw [h _ (Real.exp_pos _)]

theorem contribution_congr {p p' r r' q q' s s' : ℝ → ℝ}
    (hp : ∀ u, 0 < u → p u = p' u) (hr : ∀ u, 0 < u → r u = r' u)
    (hq : ∀ u, 0 < u → q u = q' u) (hs : ∀ u, 0 < u → s u = s' u) :
    contribution p r q s = contribution p' r' q' s' := by
  unfold contribution regular reflected
  rw [reg_eq hp,reg_eq hr,ref_eq hq,ref_eq hs,hp 1 zero_lt_one]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms log_grid
#print axioms reflected_grid
#print axioms contribution_congr
