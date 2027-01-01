import C64Sat

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
variable {n : ℕ} (E : Type) [Field E] [NumberField E]

def overLit (n : ℕ) (j : Z.ι) : ModO E (p^n) →+ Over E (T Z n j) :=
  (Over.literal (t_cast Z n j)).toAddMonoidHom

def overBlock (P : BProbe Z.series I (T Z n)) :
    Probe Z.series I (fun j => Over E (T Z n j)) :=
  (Probe.pi (fun _ : Over.Ix E => P.raw)).pull 0 (fun _ => Over.equiv.toAddMonoidHom)

def baseRead (P : BProbe Z.series I (T Z n)) :
    Probe Z.series I (fun _ => ModO E (p^n)) :=
  (Probe.pi (fun _ : Over.Ix E => (P.pull (literal Z n)).raw)).pull 0
    (fun _ => (ModO.equiv (Over.basis E) (p^n)).toAddMonoidHom)

omit [Z.WindowLaws] in
theorem coord (P : BProbe Z.series I (T Z n)) :
    (overBlock Z E P).pull 0 (overLit Z E n) = baseRead Z E P := by
  have he (Ω : World Z.series) (x : Ω.Val (fun _ => ModO E (p^n))) :
      Ω.Has ((overBlock Z E P).pull 0 (overLit Z E n)) x ↔ Ω.Has (baseRead Z E P) x := by
    unfold overBlock baseRead
    rw [World.has_pull,World.has_pull,World.has_pull,World.has_pi,World.has_pi]
    apply and_congr_right
    intro hx
    rw [and_iff_right (BProbe.tap_map hx _)]
    apply forall_congr'
    intro i
    rw [BProbe.has_pull]
    refine Iff.trans ?_ (and_iff_right (BProbe.tap_map hx
      (fun _ a => (ModO.equiv (Over.basis E) (p^n)).toAddMonoidHom a i))).symm
    have e (j : Z.ι) (a : ModO E (p^n)) : Over.equiv (overLit Z E n j a) i =
        literal Z n j (ModO.equiv (Over.basis E) (p^n) a i) :=
      Over.literal_proj (t_cast Z n j)
        (ZMod.castHom (ringChar.dvd (t_cast Z n j)) (T Z n j)) a i
    exact iff_of_eq (congrArg (Ω.Has P.raw) (funext fun j => funext fun _ => e j _))
  exact le_antisymm (Probe.le_iff.mpr fun Ω x => (he Ω x).mpr)
    (Probe.le_iff.mpr fun Ω x => (he Ω x).mp)

end
end Erdos366.Columns
