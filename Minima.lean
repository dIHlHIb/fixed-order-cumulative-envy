import Transfer

/-! Attainment of the two completion minima. Author dIHlHIb.
Written with AI assistance. No human review. -/
namespace Transfer

/-- The cost is realized, and every realized cost is at least this large. -/
def Minimum (P : Nat → Prop) (d : Nat) := P d ∧ ∀ c, P c → d ≤ c

private theorem least_of_witness {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ d, Minimum P d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,hm⟩ := smaller
      exact ih m lt hm
    · exact ⟨n,h,fun m hm => Nat.le_of_not_gt fun lt => smaller ⟨m,lt,hm⟩⟩

private def largest (f : A → Nat) (l : List A) : Nat :=
  l.foldr (fun i d => max (f i) d) 0

private theorem largest_le (f : A → Nat) (l : List A) (d : Nat) :
    largest f l ≤ d ↔ ∀ i ∈ l, f i ≤ d := by
  induction l with
  | nil => simp [largest]
  | cons i l ih =>
    change max (f i) (largest f l) ≤ d ↔ _
    rw [Nat.max_le, ih]
    simp

variable {k U : Nat}

/-- Maximum over all ordered pairs of the nonnegative load difference. -/
def spread (x : Fin (k+1) → Nat) :=
  largest (fun i => largest (fun j => x i - x j) (agents (k+1))) (agents (k+1))

theorem spread_le (x : Fin (k+1) → Nat) (d : Nat) : spread x ≤ d ↔ Fits x d := by
  have full := (agents_ok (k+1)).2.1
  simp only [spread, largest_le, full, forall_const, Fits]
  constructor
  · intro h i j
    have := h i j
    omega
  · intro h i j
    have := h i j
    omega

private theorem fits_spread (x : Fin (k+1) → Nat) : Fits x (spread x) :=
  (spread_le _ _).mp (Nat.le_refl _)

/-- Actual schedules charge exactly the current spread at every step.
The initial spread is zero. The final spread is added separately. -/
inductive ExactRun : (Fin (k+1) → Nat) → List Nat → (Fin (k+1) → Nat) → Nat → Prop
  | nil (x) : ExactRun x [] x 0
  | step {x y ps c} (a : Fin (k+1)) (p : Nat) :
      ExactRun (give x a p) ps y c → ExactRun x (p :: ps) y (spread x + c)

variable {x y : Fin (k+1) → Nat} {ps : List Nat} {a : Fin (k+1)} {p c : Nat}
  {rs : List (Fin (k+1) × Nat)}

theorem ExactRun.certify (h : ExactRun x ps y c) : Run x ps y c := by
  induction h with
  | nil => exact .nil _
  | step a p _ ih => exact .step a p (fits_spread _) ih

theorem Run.tighten (h : Run x ps y c) : ∃ d, ExactRun x ps y d ∧ d ≤ c := by
  induction h with
  | nil => exact ⟨0,.nil _,Nat.le_refl _⟩
  | step a p fit _ ih =>
    obtain ⟨d,r,le⟩ := ih
    exact ⟨_,.step a p r,Nat.add_le_add ((spread_le _ _).mpr fit) le⟩

def ExactBlock (x : Fin (k+1) → Nat) (ps : List Nat) (a : Fin (k+1)) (p : Nat)
    (w : Fin (k+1) → Nat) (c : Nat) :=
  ∃ y e, ExactRun x ps y e ∧ w = give y a p ∧ c = e + spread y

theorem ExactBlock.certify (h : ExactBlock x ps a p y c) : Block x ps a p y c := by
  obtain ⟨w,e,r,rfl,rfl⟩ := h
  exact ⟨w,e,_,r.certify,fits_spread _,rfl,rfl⟩

theorem Block.tighten (h : Block x ps a p y c) :
    ∃ d, ExactBlock x ps a p y d ∧ d ≤ c := by
  obtain ⟨w,e,f,r,fit,rfl,rfl⟩ := h
  obtain ⟨d,t,le⟩ := r.tighten
  exact ⟨_,⟨w,d,t,rfl,rfl⟩,Nat.add_le_add le ((spread_le _ _).mpr fit)⟩

inductive ExactPrefix (U : Nat) : List (Fin (k+1) × Nat) → (Fin (k+1) → Nat) → Nat → Prop
  | init {x c} : ExactRun zero (up U k) x c → ExactPrefix U [] x c
  | more {rs x c a p y e} :
      ExactPrefix U rs x c → ExactBlock x (big k U) a p y e →
      ExactPrefix U ((a,p)::rs) y (c+e)

theorem ExactPrefix.certify (h : ExactPrefix U rs x c) : Prefix k U rs x c := by
  induction h with
  | init r => exact .init r.certify
  | more _ b ih => exact .more ih b.certify

theorem Prefix.tighten (h : Prefix k U rs x c) :
    ∃ d, ExactPrefix U rs x d ∧ d ≤ c := by
  induction h with
  | init r =>
    obtain ⟨d,t,le⟩ := r.tighten
    exact ⟨_,.init t,le⟩
  | more _ b ih =>
    obtain ⟨d,t,le⟩ := ih
    obtain ⟨e,v,le'⟩ := b.tighten
    exact ⟨_,.more t v,Nat.add_le_add le le'⟩

def CompletionCost (U : Nat) (rs : List (Fin (k+1) × Nat)) (a : Fin (k+1)) (z d : Nat) :=
  ∃ x y c e, ExactPrefix U rs x c ∧ ExactBlock x (down U k) a z y e ∧
    d = c + e + spread y

def ScheduleCost (k : Nat) (ps : List Nat) (d : Nat) :=
  ∃ (y : Fin (k+1) → Nat) (c : Nat), ExactRun zero ps y c ∧ d = c + spread y

def FinalSpread (k : Nat) (ps : List Nat) (z d : Nat) :=
  ∃ (x : Fin (k+1) → Nat) (a : Fin (k+1)), Pack ps x ∧ d = spread (give x a z)

theorem completion_cost_iff (z d : Nat) : Completion k U rs a z d ↔
    ∃ c, CompletionCost U rs a z c ∧ c ≤ d := by
  constructor
  · rintro ⟨x,y,c,e,t,r,b,f,le⟩
    obtain ⟨i,h,hi⟩ := r.tighten
    obtain ⟨j,g,hj⟩ := b.tighten
    exact ⟨_,⟨x,y,i,j,h,g,rfl⟩,
      Nat.le_trans (Nat.add_le_add (Nat.add_le_add hi hj) ((spread_le _ _).mpr f)) le⟩
  · rintro ⟨_,⟨x,y,c,e,r,b,rfl⟩,le⟩
    exact ⟨x,y,c,e,_,r.certify,b.certify,fits_spread _,le⟩

theorem temporal_cost_iff (k : Nat) (ps : List Nat) (d : Nat) :
    Temporal (Fin (k+1)) ps d ↔ ∃ c, ScheduleCost k ps c ∧ c ≤ d := by
  constructor
  · rintro ⟨x,c,t,r,f,le⟩
    obtain ⟨i,h,hi⟩ := r.tighten
    exact ⟨_,⟨x,i,h,rfl⟩,Nat.le_trans (Nat.add_le_add hi ((spread_le _ _).mpr f)) le⟩
  · rintro ⟨_,⟨x,c,r,rfl⟩,le⟩
    exact ⟨x,c,_,r.certify,fits_spread _,le⟩

theorem minimumCompletion (k : Nat) (rs : List (Fin (k+1) × Nat)) (a : Fin (k+1))
    (z U : Nat) (scale : 2 * (total (values rs) + z) < U) :
    Minimum (CompletionCost U rs a z)
      ((k*k + rs.length*k*(k+1))*U + spread (give (loads rs) a z)) := by
  have lower : ∀ d, CompletionCost U rs a z d →
      (k*k + rs.length*k*(k+1))*U + spread (give (loads rs) a z) ≤ d := by
    intro d h
    obtain ⟨t,le,fit⟩ := (exactCompletion k rs a z U d scale).mp
      ((completion_cost_iff z d).mpr ⟨d,h,Nat.le_refl _⟩)
    exact Nat.le_trans (Nat.add_le_add_left ((spread_le _ _).mpr fit) _) le
  have att := (exactCompletion k rs a z U _ scale).mpr
    ⟨_,Nat.le_refl _,fits_spread _⟩
  obtain ⟨c,h,le⟩ := (completion_cost_iff _ _).mp att
  exact ⟨(Nat.le_antisymm le (lower c h)) ▸ h,lower⟩

theorem minimumTransfer (k : Nat) (ps : List Nat) (z U : Nat)
    (scale : 2 * (total ps + z) < U) :
    ∃ d, Minimum (FinalSpread k ps z) d ∧
      Minimum (ScheduleCost k (items k U ps z)) ((k*k + ps.length*k*(k+1))*U + d) := by
  have pack : ∃ x : Fin (k+1) → Nat, Pack ps x := by
    induction ps with
    | nil => exact ⟨_,.nil⟩
    | cons p ps ih =>
      obtain ⟨x,g⟩ := ih (by simp only [total] at scale; omega)
      exact ⟨_,.add 0 p g⟩
  obtain ⟨x,g⟩ := pack
  have witness : FinalSpread k ps z (spread (give x 0 z)) := ⟨x,0,g,rfl⟩
  obtain ⟨d,h,lb⟩ := least_of_witness witness
  refine ⟨d,⟨h,lb⟩,?_⟩
  have lower : ∀ c, ScheduleCost k (items k U ps z) c →
      (k*k + ps.length*k*(k+1))*U + d ≤ c := by
    intro c hc
    obtain ⟨t,le,r,a,pk,fit⟩ := (allBudgets k ps z U c scale).mp
      ((temporal_cost_iff _ _ _).mpr ⟨c,hc,Nat.le_refl _⟩)
    have dt := Nat.le_trans (lb _ ⟨r,a,pk,rfl⟩) ((spread_le _ _).mpr fit)
    exact Nat.le_trans (Nat.add_le_add_left dt _) le
  obtain ⟨r,a,pk,rfl⟩ := h
  have att := (allBudgets k ps z U _ scale).mpr
    ⟨_,Nat.le_refl _,r,a,pk,fits_spread _⟩
  obtain ⟨c,hc,le⟩ := (temporal_cost_iff _ _ _).mp att
  exact ⟨(Nat.le_antisymm le (lower c hc)) ▸ hc,lower⟩

#print axioms spread_le
#print axioms completion_cost_iff
#print axioms temporal_cost_iff
#print axioms minimumCompletion
#print axioms minimumTransfer

end Transfer
