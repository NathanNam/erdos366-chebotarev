import SK369Clip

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


open Global366.SlotEnergy.Component.Splice.Cross
open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1600000
variable {j l h : ℕ}

def start369 (n j t : ℕ) := min (Interlace.mesh n j t) (n/2)

omit [IsGalois ℚ E] in
theorem plateau369 (he : Even n) (p : Aut E) (t : ℕ) (b : Bool) (i : Fin (n+1))
    (hneed : ((Clock.all E n j).phase p t b).need i) (u : Freq) :
    ((Clock.all E n j).phase p t b).line i false (traceSpec u) =
      if b then (traceSpec u).ceiling n (start369 n j t)
      else (traceSpec u).bottom n (start369 n j t) := by
  have hh : start369 n j t ≤ start369 n j (t+1) :=
    min_le_min (Interlace.mesh_mono n j (Nat.le_succ _)) le_rfl
  cases b
  · exact (falls369 he hh i hneed).2 u
  · exact (rises369 he hh i hneed).2 u

omit [IsGalois ℚ E] in
theorem fixedPick369 (he : Even n) (p q : Aut E) (t : ℕ) (b : Bool)
    (i a : Fin (n+1))
    (hs : ((Clock.all E n j).phase p t b).need i ↔ ((Clock.all E n j).phase q t b).need a)
    (w : Bool) (s : Port) :
    ((Clock.all E n j).phase p t b).pick i false w s =
    ((Clock.all E n j).phase q t b).pick a false w s := by
  have eq : (Clock.all E n j).phase q t b = (Clock.all E n j).phase p t b := by
    cases b <;> rfl
  rw [eq] at hs ⊢
  let D := (Clock.all E n j).phase p t b
  by_cases h : D.need i
  · have ha := hs.mp h
    have hl : D.line i false (viewAt s) = D.line a false (viewAt s) :=
      (plateau369 he p t b i h ⟨grid.z s.2,grid_pos _⟩).trans (plateau369 he p t b a ha _).symm
    change D.pick i false w s = D.pick a false w s
    unfold Change.pick
    rw [ite_eq_left h,ite_eq_left ha,hl]
  · have ha := mt hs.mpr h
    change D.pick i false w s = D.pick a false w s
    unfold Change.pick
    rw [ite_eq_right h,ite_eq_right ha]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.start369
#print axioms Erdos366.Skeleton.Neutral.plateau369
#print axioms Erdos366.Skeleton.Neutral.fixedPick369
