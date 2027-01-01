import AO76Upper

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

variable {L : PriceModel} {X V : Type} [Fintype X] [Nonempty X] [Fintype V] [AddCommGroup V]
  {A : Env X} {I J K : Sector} {b : Body L X} {x : X → V} {d : ℝ}

omit [Nonempty X] [Fintype V] [AddCommGroup V] in
theorem raised (hx : Holds b (tap L 0 x)) (p : Plane) :
    Holds (b.shift p) (tap L p x) := by
  simpa only [shift_tap,zero_add] using hx.shift p

theorem twice (h : I.Bisect J K) (hd : 0 ≤ d) (hb : b.Sep)
    (ht : A.Typed I x) (hx : Holds b (tap L 0 x)) :
    let c := b.shift (up d + up d)
    (attach c x d).cost (arena A J K V) ≤ c.cost A + price I d (Real.log (Fintype.card V)) := by
  let c := b.shift (up d + up d)
  have hc : c.Sep := hb.shift _
  have hh : Holds c (tap L (up d + up d) x) := raised hx _
  have he : (c + tap L (up d) x).cost A = c.cost A :=
    cool hc ht hh (by intro s _; simp [temp_add,hd])
  have hm : c ≤ c + tap L (up d) x := c.le_add _
  have hle : attach c x d ≤ attach (c + tap L (up d) x) x d :=
    add_le_add (add_le_add (comap_mono hm _) le_rfl) le_rfl
  have ht' := cost_mono (arena A J K V) (attach_sep hc) (attach_sep (hc.add_right _)) hle
  have hq : Holds (c + tap L (up d) x) (tap L (up d) x) := holds_tap.left _
  rw [high h hd (hc.add_right _) hq, he] at ht'
  exact ht'

theorem midpoint (A : Env X) (hb : b.Sep) (x : X → V) (d : ℝ) (J K : Sector) :
    let Γ := arena A J K V
    let F := fun c => (attach c x d).cost Γ - c.cost A
    2 * F (b.shift (up d)) ≤ F b + F (b.shift (up d + up d)) := by
  let p := up d
  have hs : Slide (1/2) b (b.shift (p+p)) (b.shift p) := by
    simpa [← two_smul ℝ, smul_smul] using (Slide.refl (t := 1/2) b).shift 0 (p+p)
  have hm : Slide (1/2) (attach b x d) (attach (b.shift (p+p)) x d)
      (attach (b.shift p) x d) :=
    ((hs.comap Prod.fst).add (.refl _)).add (.refl _)
  have hl := cost_slide (arena A J K V) hm ⟨by norm_num,by norm_num⟩
    (attach_sep hb) (attach_sep (hb.shift _)) (attach_sep (hb.shift _))
  have hc : (b.shift (p+p)).cost A + b.cost A = 2 * (b.shift p).cost A := by
    rw [← shift_shift, cost_shift A (hb.shift _),cost_shift A hb]
    ring
  change 2 * ((attach (b.shift p) x d).cost (arena A J K V) - (b.shift p).cost A) ≤
    ((attach b x d).cost (arena A J K V) - b.cost A) +
    ((attach (b.shift (p+p)) x d).cost (arena A J K V) - (b.shift (p+p)).cost A)
  linarith only [hl,hc]

end
end Erdos366.Splice
