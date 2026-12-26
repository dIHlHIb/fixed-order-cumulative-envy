import Std

/-! A range minimization problem embedded in fixed-order cumulative envy.
    A cost certificate may overestimate individual spreads. Its total must
    fit the requested budget. The empty prefix contributes zero. -/

namespace Transfer

variable {A : Type} [DecidableEq A]

def zero : A → Nat := fun _ => 0

def give (x : A → Nat) (a : A) (p : Nat) : A → Nat :=
  fun i => if i = a then x i + p else x i

def Fits (x : A → Nat) (d : Nat) : Prop := ∀ i j, x i ≤ x j + d

/-- Charge immediately BEFORE each item. Charge the final state separately. -/
inductive Run : (A → Nat) → List Nat → (A → Nat) → Nat → Prop
  | nil (x) : Run x [] x 0
  | step {x y ps d c} (a : A) (p : Nat) :
      Fits x d → Run (give x a p) ps y c → Run x (p :: ps) y (d+c)

def Temporal (A : Type) [DecidableEq A] (ps : List Nat) (budget : Nat) : Prop :=
  ∃ (x : A → Nat) (c d : Nat), Run zero ps x c ∧ Fits x d ∧ c + d ≤ budget

/-- The small items preceding the last one are stored newest first. -/
inductive Pack : List Nat → (A → Nat) → Prop
  | nil : Pack [] zero
  | add {ps x} (a : A) (p : Nat) : Pack ps x → Pack (p :: ps) (give x a p)

def Static (A : Type) [DecidableEq A] (ps : List Nat) (z D : Nat) : Prop :=
  ∃ (r : A → Nat) (a : A), Pack ps r ∧ Fits (give r a z) D

def total : List Nat → Nat
  | [] => 0
  | p :: ps => p + total ps

/-- k is the number of agents minus one. -/
def up (U : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => up U k ++ [(k+1)*U]

def down (U : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => (k+1)*U :: down U k

def big (k U : Nat) : List Nat := List.replicate k ((k+1)*U)

def start (k U : Nat) : List Nat → List Nat
  | [] => up U k
  | p :: ps => start k U ps ++ (big k U ++ [p])

def items (k U : Nat) (ps : List Nat) (z : Nat) :=
  start k U ps ++ (down U k ++ [z])

def base (k U : Nat) : List Nat → Nat
  | [] => total (up U k) - k*U
  | _ :: ps => base k U ps + total (big k U)

def offset (k U : Nat) (ps : List Nat) := base k U ps + total (down U k)

variable {x y w r : A → Nat} {p c d k U b z : Nat} {ps qs : List Nat}

theorem total_app (ps qs : List Nat) : total (ps ++ qs) = total ps + total qs := by
  induction ps with
  | nil => simp [total]
  | cons a l ih => simp [total, ih, Nat.add_assoc]

theorem lengths (U k : Nat) : (up U k).length = k ∧ (down U k).length = k := by
  induction k with
  | zero => simp [up, down]
  | succ k ih => simp [up, down, ih]

theorem Pack.bound (h : Pack ps r) (i : A) : r i ≤ total ps := by
  induction h with
  | nil => simp [zero]
  | add a p _ ih => simp only [give, total]; split <;> omega

theorem Run.join (h : Run x ps y c) (g : Run y qs w d) :
    Run x (ps ++ qs) w (c+d) := by
  induction h with
  | nil => simpa using g
  | step a p fit _ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .step a p fit (ih g)

theorem Run.cut (h : Run x (ps ++ qs) y c) :
    ∃ w e f, Run x ps w e ∧ Run w qs y f ∧ c = e+f := by
  induction ps generalizing x c with
  | nil => exact ⟨x, 0, c, .nil _, h, by simp⟩
  | cons p ps ih =>
    cases h with
    | @step _ _ _ d t a _ fit rest =>
      obtain ⟨v, e, f, h₁, h₂, eq⟩ := ih rest
      exact ⟨v, d+e, f, .step a p fit h₁, h₂, by omega⟩

theorem Run.single (h : Run x [p] y c) : Fits x c ∧ ∃ a, y = give x a p := by
  cases h with
  | step a _ fit rest =>
    cases rest
    exact ⟨by simpa using fit, a, rfl⟩

theorem one (a : A) (p : Nat) (fit : Fits x c) : Run x [p] (give x a p) c := by
  simpa using Run.step a p fit (Run.nil (give x a p))

/- Lower bound. In fewer steps than there are agents, at least one
   agent's load stays unchanged. -/
theorem Run.untouched (h : Run x ps y c) (l : List A) (nd : l.Nodup)
    (hl : ps.length < l.length) : ∃ i ∈ l, y i = x i := by
  induction h generalizing l with
  | nil =>
    cases l with
    | nil => simp at hl
    | cons i _ => exact ⟨i, by simp, rfl⟩
  | @step x y ps _ _ a p _ _ ih =>
    simp only [List.length_cons] at hl
    by_cases ha : a ∈ l
    · obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp ha
      simp only [List.length_append, List.length_cons] at hl
      simp only [List.Nodup, List.pairwise_append, List.pairwise_cons] at nd
      have sub : (s ++ t).Nodup := List.pairwise_append.mpr
        ⟨nd.1, nd.2.1.2, fun i hi j hj => nd.2.2 i hi j (by simp [hj])⟩
      obtain ⟨i,hi,eq⟩ := ih _ sub (by rw [List.length_append]; omega)
      have ne : i ≠ a := by
        rcases List.mem_append.mp hi with hs | ht
        · exact nd.2.2 i hs a (by simp)
        · exact Ne.symm (nd.2.1.1 i ht)
      exact ⟨i, by simpa [ne] using hi, by simpa [give, ne] using eq⟩
    · obtain ⟨i,hi,eq⟩ := ih _ nd (by omega)
      have ne : i ≠ a := by intro e; exact ha (e ▸ hi)
      exact ⟨i,hi,by simpa [give, ne] using eq⟩

/-- Telescope along the actual recipients, without assuming a greedy order. -/
theorem Run.telescope (h : Run x ps y c) (i : A) :
    ∃ j, x i + total ps ≤ c + y j := by
  induction h generalizing i with
  | nil => exact ⟨i, by simp [total]⟩
  | step a p fit _ ih =>
    obtain ⟨j,hj⟩ := ih a
    have := fit i a
    simp only [give, if_true] at hj
    exact ⟨j, by simp only [total]; omega⟩

theorem Run.block (h : Run x ps y c) (l : List A) (nd : l.Nodup)
    (hl : ps.length < l.length) (fit : Fits y d) : total ps ≤ c + d := by
  obtain ⟨i,_,eq⟩ := h.untouched l nd hl
  obtain ⟨j,hj⟩ := h.telescope i
  have := fit j i
  omega

theorem Run.initBound (h : Run (zero : A → Nat) (up U k) y c)
    (l : List A) (nd : l.Nodup) (hl : k < l.length) :
    total (up U k) ≤ c + k*U := by
  induction k generalizing y c with
  | zero => simp [up, total]
  | succ k ih =>
    rw [up, total_app]
    obtain ⟨w,e,f,h₁,h₂,eq⟩ := h.cut
    have fit := h₂.single.1
    have bound := ih h₁ (by omega)
    have extra : k*U ≤ f := by
      cases k with
      | zero => simp
      | succ k =>
        obtain ⟨j,_,hj⟩ := h₁.untouched l nd (by rw [(lengths ..).1]; omega)
        rw [up] at h₁
        obtain ⟨v,_,_,_,g,_⟩ := h₁.cut
        obtain ⟨i,hi⟩ := g.single.2
        have := fit i j
        rw [hj, hi] at this
        simp [zero, give] at this
        omega
    simp only [total]
    omega


def Aligned (U : Nat) (r x : A → Nat) := ∀ i, ∃ t, x i = r i + t*U

theorem Aligned.large (h : Aligned U r x) (a : A) (mul : ∃ t, p = t*U) :
    Aligned U r (give x a p) := by
  obtain ⟨v,rfl⟩ := mul
  intro i
  obtain ⟨t,ht⟩ := h i
  by_cases e : i = a
  · subst i
    exact ⟨t+v, by simp [give, ht, Nat.add_mul, Nat.add_assoc]⟩
  · exact ⟨t, by simp [give, e, ht]⟩

theorem Aligned.small (h : Aligned U r x) (a : A) (p : Nat) :
    Aligned U (give r a p) (give x a p) := by
  intro i
  obtain ⟨t,ht⟩ := h i
  exact ⟨t, by simp only [give]; split <;> omega⟩

theorem Aligned.run (h : Aligned U r x) (g : Run x ps y c)
    (mul : ∀ p ∈ ps, ∃ t, p = t*U) : Aligned U r y := by
  induction g with
  | nil => exact h
  | step a p _ _ ih => exact ih (h.large a (mul p (by simp))) (fun v hv => mul v (by simp [hv]))

omit [DecidableEq A] in
theorem Aligned.finalFit (h : Aligned U r x) (small : ∀ i, 2 * r i < U)
    (fit : Fits x d) : Fits r d := by
  intro i j
  obtain ⟨a,ha⟩ := h i
  obtain ⟨b,hb⟩ := h j
  have hi := small i
  have hj := small j
  have f := fit i j
  have g := fit j i
  by_cases ab : b ≤ a
  · have := Nat.mul_le_mul_right U ab
    omega
  · have := Nat.mul_le_mul_right U (show a+1 ≤ b by omega)
    rw [Nat.succ_mul] at this
    omega

theorem multiples (k U p : Nat) (m : p ∈ up U k ∨ p ∈ down U k ∨ p ∈ big k U) :
    ∃ t, p = t*U := by
  rcases m with m | m
  · induction k with
    | zero => simp [up] at m
    | succ k ih =>
      simp only [up, List.mem_append, List.mem_singleton] at m
      exact m.elim ih (fun e => ⟨_, e⟩)
  rcases m with m | m
  · induction k with
    | zero => simp [down] at m
    | succ k ih =>
      simp only [down, List.mem_cons] at m
      exact m.elim (fun e => ⟨_,e⟩) ih
  · exact ⟨k+1, (List.mem_replicate.mp m).2⟩

theorem Run.extract (h : Run (zero : A → Nat) (start k U ps) y c)
    (l : List A) (nd : l.Nodup) (hl : k < l.length) :
    base k U ps ≤ c ∧ ∃ r, Pack ps r ∧ Aligned U r y := by
  induction ps generalizing y c with
  | nil =>
    rw [start] at h
    have := h.initBound l nd hl
    exact ⟨by rw [base]; omega, zero, .nil,
      Aligned.run (fun _ => ⟨0, by simp⟩) h (fun p m => multiples k U p (.inl m))⟩
  | cons p ps ih =>
    rw [start] at h
    obtain ⟨v,e,f,h₁,h₂,eq⟩ := h.cut
    obtain ⟨bd,r,pack,al⟩ := ih h₁
    obtain ⟨w,g,t,h₃,h₄,eq'⟩ := h₂.cut
    obtain ⟨fit,a,rfl⟩ := h₄.single
    have pay := h₃.block l nd (by simpa [big] using hl) fit
    have mid := al.run h₃ (fun v m => multiples k U v (.inr (.inr m)))
    exact ⟨by rw [base]; omega, _, .add a p pack, mid.small a p⟩

theorem lower (l : List A) (nd : l.Nodup) (hl : k < l.length)
    (scale : 2 * (total ps + z) < U)
    (h : Temporal A (items k U ps z) d) :
    ∃ t, offset k U ps + t ≤ d ∧ Static A ps z t := by
  obtain ⟨y,c,t,walk,fit,le⟩ := h
  unfold items at walk
  obtain ⟨v,e,f,h₁,h₂,eq⟩ := walk.cut
  obtain ⟨bd,r,pack,al⟩ := h₁.extract l nd hl
  obtain ⟨w,g,s,h₃,h₄,eq'⟩ := h₂.cut
  obtain ⟨fw,a,rfl⟩ := h₄.single
  have pay := h₃.block l nd (by rw [(lengths ..).2]; exact hl) fw
  have mid := al.run h₃ (fun v m => multiples k U v (.inr (.inl m)))
  refine ⟨t,by unfold offset; omega,r,a,pack,(mid.small a z).finalFit ?_ fit⟩
  intro i
  have := pack.bound i
  simp only [give]; split <;> omega

/-- An unrestricted run on the large goods, followed by one specified handoff. -/
def Block (x : A → Nat) (ps : List Nat) (a : A) (p : Nat) (w : A → Nat) (c : Nat) :=
  ∃ (y : A → Nat) (e f : Nat), Run x ps y e ∧ Fits y f ∧ w = give y a p ∧ c = e + f

theorem Block.forget {a : A} (h : Block x ps a p w c) : Run x (ps ++ [p]) w c := by
  obtain ⟨y,e,f,g,fit,rfl,rfl⟩ := h
  exact g.join (one a p fit)

/- Upper bound. A list of recipients sorted both before and after their
   moves. Every selected load rises to at least the old maximum. -/
def Ordered (l : List A) (x : A → Nat) := l.Pairwise (fun i j => x i ≤ x j)

def prices (l : List A) (x y : A → Nat) := l.map (fun i => y i - x i)

variable {l : List A} {u : A}

theorem liftRun (nd : l.Nodup) (sx : Ordered l x) (sy : Ordered l y)
    (outside : ∀ j, j ∉ l → x j = y j ∧ ∀ i ∈ l, x i ≤ x j)
    (H : Nat) (cap : ∀ i, x i ≤ H) (raised : ∀ i ∈ l, H ≤ y i) :
    ∃ e m, Run x (prices l x y) y e ∧ e + m = H + total (prices l x y) ∧
      ∀ i, y i ≤ m := by
  induction l generalizing x H with
  | nil =>
    have eq : x = y := funext (fun i => (outside i (by simp)).1)
    subst y
    exact ⟨0,H,.nil _,by simp [prices,total],cap⟩
  | cons a l ih =>
    obtain ⟨na,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨ax,sx'⟩ := List.pairwise_cons.mp sx
    obtain ⟨ay,sy'⟩ := List.pairwise_cons.mp sy
    have ha := raised a (by simp)
    have minA (i : A) : x a ≤ x i := by
      by_cases mem : i ∈ a :: l
      · rcases List.mem_cons.mp mem with rfl | hi
        · exact Nat.le_refl _
        exact ax i hi
      exact (outside i mem).2 a (by simp)
    let v := give x a (y a - x a)
    have va : v a = y a := by simp [v,give,Nat.add_sub_of_le (Nat.le_trans (cap a) ha)]
    have vn (i : A) (ne : i ≠ a) : v i = x i := by simp [v,give,ne]
    have vl (i : A) (mi : i ∈ l) : v i = x i := vn i (by rintro rfl; contradiction)
    have sv : Ordered l v := by
      unfold Ordered
      exact List.Pairwise.imp_of_mem (fun {i j} hi hj h => by rw [vl i hi, vl j hj]; exact h) sx'
    have out (j : A) (nj : j ∉ l) : v j = y j ∧ ∀ i ∈ l, v i ≤ v j := by
      by_cases e : j = a
      · subst j
        exact ⟨va,fun i hi => by rw [vl i hi,va]; exact Nat.le_trans (cap i) ha⟩
      obtain ⟨eq,lo⟩ := outside j (by simp [e,nj])
      rw [vn j e]
      exact ⟨eq,fun i hi => by rw [vl i hi]; exact lo i (by simp [hi])⟩
    have vc (i : A) : v i ≤ y a := by
      by_cases e : i = a
      · rw [e,va]; exact Nat.le_refl _
      rw [vn i e]; exact Nat.le_trans (cap i) ha
    obtain ⟨e,m,g,eq,endcap⟩ := ih nd' sv sy' out (y a) vc ay
    have same : prices l v y = prices l x y := by
      exact List.map_congr_left (fun i hi => by rw [vl i hi])
    rw [same] at g eq
    have fits : Fits x (H - x a) := by
      intro i j
      have := minA j
      have := cap i
      omega
    refine ⟨H - x a + e, m, .step a _ fits g, ?_, endcap⟩
    change H - x a + e + m = H + ((y a - x a) + total (prices l x y))
    have := cap a
    omega

theorem liftBlock (nd : l.Nodup) (sx : Ordered l x) (sy : Ordered l y)
    (outside : ∀ j, j ∉ l → x j = y j)
    (H : Nat) (cap : ∀ i, x i ≤ H) (floor : ∀ i, H ≤ y i)
    (a : A) (p : Nat) :
    Block x (prices l x y) a p (give y a p) (total (prices l x y)) := by
  have out (j : A) (nj : j ∉ l) : x j = y j ∧ ∀ i ∈ l, x i ≤ x j := by
    exact ⟨outside j nj,fun i _ => by rw [outside j nj]; exact Nat.le_trans (cap i) (floor j)⟩
  obtain ⟨e,m,g,eq,endcap⟩ := liftRun nd sx sy out H cap (fun i _ => floor i)
  have fit : Fits y (m-H) := by
    intro i j
    have := endcap i
    have := floor j
    omega
  have := floor a
  have := endcap a
  have cost : e + (m-H) = total (prices l x y) := by omega
  exact ⟨y,e,m-H,g,fit,rfl,cost.symm⟩

/-- Along the list the large loads are b, b+U, ... . The extra load is r. -/
def Stair (U : Nat) (r x : A → Nat) : Nat → List A → Prop
  | _, [] => True
  | b, a :: l => x a = b + r a ∧ Stair U r x (b+U) l

omit [DecidableEq A] in
theorem Stair.low (h : Stair U r x b l) (i : A) (mi : i ∈ l) : b ≤ x i := by
  induction l generalizing b with
  | nil => contradiction
  | cons a l ih =>
    rw [Stair] at h
    rcases List.mem_cons.mp mi with rfl | m
    · omega
    have := ih h.2 m
    omega

omit [DecidableEq A] in
theorem Stair.ord (h : Stair U r x b l) (sm : ∀ i, r i ≤ U) : Ordered l x := by
  induction l generalizing b with
  | nil => exact .nil
  | cons a l ih =>
    rw [Stair] at h
    exact .cons (fun i mi => by have := h.2.low i mi; have := sm a; omega) (ih h.2)

omit [DecidableEq A] in
theorem Stair.endpoints (h : Stair U r x b (l ++ [u])) :
    Stair U r x b l ∧ x u = b + l.length * U + r u := by
  induction l generalizing b with
  | nil => simpa [Stair] using h
  | cons a l ih =>
    rw [List.cons_append, Stair] at h
    obtain ⟨s,e⟩ := ih h.2
    exact ⟨⟨h.1,s⟩, by rw [List.length_cons,Nat.succ_mul]; omega⟩

omit [DecidableEq A] in
theorem Stair.shift (h : Stair U r x b l) {b' t : Nat} (e : b' = b+t)
    (g : ∀ i ∈ l, y i = x i + t) : Stair U r y b' l := by
  induction l generalizing b b' with
  | nil => trivial
  | cons a l ih =>
    rw [Stair] at h ⊢
    exact ⟨by have := g a (by simp); omega,
      ih h.2 (by omega) (fun i mi => g i (by simp [mi]))⟩

theorem Stair.giveBoth (h : Stair U r x b l) (a : A) (p : Nat) :
    Stair U (give r a p) (give x a p) b l := by
  induction l generalizing b with
  | nil => trivial
  | cons i l ih =>
    rw [Stair] at h ⊢
    exact ⟨by simp only [give]; split <;> omega, ih h.2⟩


structure Roster (k : Nat) (q : List A) : Prop where
  nd : q.Nodup
  full : ∀ i, i ∈ q
  size : q.length = k+1

omit [DecidableEq A] in
theorem Roster.turn (q : Roster k (u :: l)) : Roster k (l ++ [u]) := by
  obtain ⟨nu,nl⟩ := List.nodup_cons.mp q.nd
  refine ⟨List.pairwise_append.mpr ⟨nl,by simp,?_⟩, ?_, ?_⟩
  · intro i hi j hj
    obtain rfl := List.mem_singleton.mp hj
    exact fun e => nu (e ▸ hi)
  · intro i
    simpa [or_comm] using q.full i
  · simpa using q.size

omit [DecidableEq A] in
theorem Roster.tail (q : Roster k (u :: l)) : l.length = k := by simpa using q.size

omit [DecidableEq A] in
theorem Roster.only (q : Roster k (u :: l)) (i : A) (h : i ∉ l) : i = u :=
  (List.mem_cons.mp (q.full i)).resolve_right h

theorem makeStair (nd : l.Nodup) (U b : Nat) : ∃ x, Stair U zero x b l := by
  induction l generalizing b with
  | nil => exact ⟨zero,trivial⟩
  | cons a l ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨x,h⟩ := ih nd (b+U)
    let y := fun i => if i = a then b else x i
    refine ⟨y,?_⟩
    rw [Stair]
    refine ⟨by simp [zero,y],h.shift (t:=0) (by simp) ?_⟩
    intro i hi
    have ne : i ≠ a := by rintro rfl; contradiction
    simp [y,ne]

omit [DecidableEq A] in
theorem Stair.upPrices (s : Stair U zero x ((b+1)*U) l) :
    up U (b+l.length) = up U b ++ prices l zero x := by
  induction l generalizing b with
  | nil => simp [prices]
  | cons a l ih =>
    rw [Stair] at s
    have g := ih (b:=b+1) (by rw [Nat.succ_mul (b+1)]; exact s.2)
    rw [List.length_cons, show b+(l.length+1)=(b+1)+l.length by omega,g,up]
    simp [prices, s.1, zero]

omit [DecidableEq A] in
theorem Stair.downPrices (s : Stair U r x b l) :
    prices l x (fun i => b + l.length * U + r i) = down U l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [Stair] at s
    have eq : b + (a::l).length * U = (b+U) + l.length * U := by
      rw [List.length_cons,Nat.succ_mul]; omega
    change (_ - x a) :: prices l x (fun i => b + (a :: l).length * U + r i) = _
    rw [eq, ih s.2, List.length_cons, down]
    congr 1
    change b+U+l.length*U+r a - x a = (l.length+1)*U
    rw [Nat.succ_mul]
    omega

theorem initial (q : Roster k (u :: l)) (U : Nat) :
    ∃ (x : A → Nat) (c : Nat), Run zero (up U k) x c ∧
      c ≤ base k U [] ∧ Stair U zero x 0 (u::l) := by
  obtain ⟨x,h⟩ := makeStair q.nd U 0
  obtain ⟨_,nd⟩ := List.nodup_cons.mp q.nd
  have ox : Ordered l x := (List.pairwise_cons.mp (h.ord (by simp [zero]))).2
  have oz : Ordered l (zero : A → Nat) :=
    List.Pairwise.imp (fun {_ _} _ => Nat.le_refl 0) nd
  have out (j : A) (nj : j ∉ l) : zero j = x j ∧ ∀ i ∈ l, zero i ≤ zero j := by
    rw [q.only j nj]
    simp [zero,(show x u = 0 + zero u from h.1)]
  obtain ⟨e,m,g,eq,cap⟩ := liftRun nd oz ox out 0 (by simp [zero]) (by simp)
  have pr : up U k = prices l zero x := by
    have st : Stair U zero x ((0+1)*U) l := by simpa using (show Stair U zero x (0+U) l from h.2)
    simpa [q.tail,up] using st.upPrices (b:=0)
  rw [← pr] at g eq
  have high : k * U ≤ m := by
    cases k with
    | zero => simp
    | succ k =>
      rw [up] at g
      obtain ⟨v,_,_,_,r',_⟩ := g.cut
      obtain ⟨a,eq'⟩ := r'.single.2
      have := cap a
      rw [eq'] at this
      simp only [give,if_true] at this
      omega
  exact ⟨x,e,g,by rw [base]; omega,h⟩

theorem rotateBlock (q : Roster k (u :: l))
    (h : Stair U r x b (l ++ [u])) (sm : ∀ i, r i ≤ U) (a : A) (p : Nat) :
    ∃ y, Block x (big k U) a p y (total (big k U)) ∧
      Stair U (give r a p) y (b+k*U) (u :: l) := by
  let y := fun i => if i = u then x i else x i + (k+1)*U
  obtain ⟨nu,nd⟩ := List.nodup_cons.mp q.nd
  have move (i : A) (hi : i ∈ l) : y i = x i + (k+1)*U := by
    have ne : i ≠ u := by rintro rfl; contradiction
    simp [y,ne]
  obtain ⟨s,e⟩ := h.endpoints
  rw [q.tail] at e
  have sy : Stair U r y (b+k*U) (u::l) := by
    rw [Stair]
    exact ⟨by simpa [y] using e, s.shift (by rw [Nat.succ_mul]; omega) move⟩
  have last := (List.pairwise_append.mp (h.ord sm)).2.2
  have cap (i : A) : x i ≤ x u := by
    rcases List.mem_cons.mp (q.full i) with rfl | hi
    · exact Nat.le_refl _
    exact last i hi u (by simp)
  have floor (i : A) : x u ≤ y i := by
    rcases List.mem_cons.mp (q.full i) with rfl | hi
    · simp [y]
    have := (List.pairwise_cons.mp (sy.ord sm)).1 i hi
    simpa [y] using this
  have g := liftBlock nd (s.ord sm) (List.pairwise_cons.mp (sy.ord sm)).2
    (fun j nj => by simp [y,q.only j nj]) (x u) cap floor a p
  have pr : prices l x y = big k U := by
    have eq : prices l x y = l.map (fun _ => (k+1)*U) :=
      List.map_congr_left (by intro i hi; rw [move i hi]; omega)
    rw [eq, List.map_const',q.tail]; rfl
  rw [pr] at g
  exact ⟨_,g,sy.giveBoth a p⟩


/-- Each entry pairs an original good's owner with its value, newest first. -/
def values (rs : List (A × Nat)) := rs.map Prod.snd

def loads : List (A × Nat) → (A → Nat)
  | [] => zero
  | (a,p) :: rs => give (loads rs) a p

variable {rs : List (A × Nat)}

theorem loads_pack (rs : List (A × Nat)) : Pack (values rs) (loads rs) := by
  induction rs with
  | nil => exact .nil
  | cons i rs ih => exact .add i.1 i.2 ih

theorem Pack.owners (h : Pack ps r) : ∃ rs, values rs = ps ∧ loads rs = r := by
  induction h with
  | nil => exact ⟨[],rfl,rfl⟩
  | add a p _ ih =>
    obtain ⟨rs,rfl,rfl⟩ := ih
    exact ⟨(a,p)::rs,rfl,rfl⟩

inductive Prefix (k U : Nat) : List (A × Nat) → (A → Nat) → Nat → Prop
  | init {x c} : Run zero (up U k) x c → Prefix k U [] x c
  | more {rs x c a p y e} :
      Prefix k U rs x c → Block x (big k U) a p y e → Prefix k U ((a,p)::rs) y (c+e)

theorem Prefix.forget (h : Prefix k U rs x c) :
    Run zero (start k U (values rs)) x c := by
  induction h with
  | init g => exact g
  | more _ b ih => exact ih.join b.forget

theorem Prefix.aligned (h : Prefix k U rs x c) : Aligned U (loads rs) x := by
  induction h with
  | init g =>
    exact Aligned.run (fun _ => ⟨0, by simp [loads]⟩) g (fun p m => multiples k U p (.inl m))
  | more _ b ih =>
    obtain ⟨_,_,_,g,_,rfl,_⟩ := b
    exact (ih.run g (fun p m => multiples k U p (.inr (.inr m)))).small _ _

def Completion (k U : Nat) (rs : List (A × Nat)) (a : A) (z budget : Nat) :=
  ∃ (x y : A → Nat) (c e t : Nat), Prefix k U rs x c ∧ Block x (down U k) a z y e ∧
    Fits y t ∧ c+e+t ≤ budget

theorem Completion.forget {a : A} (h : Completion k U rs a z d) :
    Temporal A (items k U (values rs) z) d := by
  obtain ⟨x,y,c,e,t,g,f,fit,le⟩ := h
  exact ⟨y,_,t,g.forget.join f.forget,fit,le⟩

/-- Work backwards from any desired order of the base levels. -/
theorem prepare (rs : List (A × Nat)) (sm : total (values rs) ≤ U)
    (q : List A) (hq : Roster k q) :
    ∃ (x : A → Nat) (c b : Nat), Prefix k U rs x c ∧
      c ≤ base k U (values rs) ∧ Stair U (loads rs) x b q := by
  induction rs generalizing q with
  | nil =>
    cases q with
    | nil => have := hq.size; simp at this
    | cons u l =>
      obtain ⟨x,c,g,le,s⟩ := initial hq U
      exact ⟨x,c,0,.init g,le,s⟩
  | cons pair rs ih =>
    obtain ⟨a,p⟩ := pair
    cases q with
    | nil => have := hq.size; simp at this
    | cons u l =>
      change p + total (values rs) ≤ U at sm
      obtain ⟨x,c,b,g,le,s⟩ := ih (by omega) _ hq.turn
      have small (i : A) : loads rs i ≤ U := by have := (loads_pack rs).bound i; omega
      obtain ⟨y,h',s'⟩ := rotateBlock hq s small a p
      exact ⟨y,_,_,.more g h',by change _ ≤ base k U (values rs) + total (big k U); omega,s'⟩

omit [DecidableEq A] in
theorem Roster.sort (q : List A) (hq : Roster k q) (r : A → Nat) :
    ∃ q', Roster k q' ∧ Ordered q' r := by
  let le := fun i j => decide (r i ≤ r j)
  have eq := List.mergeSort_perm q le
  refine ⟨_,⟨eq.symm.nodup hq.nd,fun i => eq.mem_iff.mpr (hq.full i),
    eq.length_eq.trans hq.size⟩,?_⟩
  have tr (i j k : A) : le i j = true → le j k = true → le i k = true := by
    simp [le]; omega
  have tt (i j : A) : (le i j || le j i) = true := by simp [le]; omega
  simpa [Ordered,le] using List.sorted_mergeSort tr tt q

theorem settle (q : Roster k (u::l)) (sr : Ordered (u::l) r)
    (s : Stair U r x b (l ++ [u])) (sm : ∀ i, r i ≤ U) (a : A) (z : Nat) :
    Block x (down U k) a z (give (fun i => b+k*U+r i) a z) (total (down U k)) := by
  let y := fun i => b+k*U+r i
  obtain ⟨s',e⟩ := s.endpoints
  rw [q.tail] at e
  have sy : Ordered l y := List.Pairwise.imp
    (fun {_ _} h => Nat.add_le_add_left h (b+k*U)) (List.pairwise_cons.mp sr).2
  have cap (i : A) : x i ≤ x u := by
    rcases List.mem_cons.mp (q.full i) with rfl | hi
    · exact Nat.le_refl _
    exact (List.pairwise_append.mp (s.ord sm)).2.2 i hi u (by simp)
  have floor (i : A) : x u ≤ y i := by
    rw [e]
    apply Nat.add_le_add_left
    rcases List.mem_cons.mp (q.full i) with rfl | hi
    · exact Nat.le_refl _
    exact (List.pairwise_cons.mp sr).1 i hi
  have g := liftBlock (List.nodup_cons.mp q.nd).2 (s'.ord sm) sy
    (fun j nj => by rw [q.only j nj]; exact e) (x u) cap floor a z
  have pr : prices l x y = down U k := by simpa [q.tail,y] using s'.downPrices
  rw [pr] at g
  exact g

theorem prescribed (q : List A) (hq : Roster k q) (a : A)
    (scale : 2 * (total (values rs) + z) < U) :
    Completion k U rs a z d ↔
      ∃ t, offset k U (values rs) + t ≤ d ∧ Fits (give (loads rs) a z) t := by
  constructor
  · rintro ⟨x,y,c,e,t,h,blk,fit,le⟩
    have len : k < q.length := by rw [hq.size]; omega
    have pay := (h.forget.extract q hq.nd len).1
    obtain ⟨v,f,g,run,cap,rfl,rfl⟩ := blk
    have cost := run.block q hq.nd (by rw [(lengths ..).2]; exact len) cap
    have mid := h.aligned.run run (fun p m => multiples k U p (.inr (.inl m)))
    refine ⟨t,by unfold offset; omega,(mid.small a z).finalFit ?_ fit⟩
    intro i
    have := (loads_pack rs).bound i
    simp only [give]; split <;> omega
  · rintro ⟨t,le,fit⟩
    obtain ⟨s,ro,sorted⟩ := hq.sort q (loads rs)
    cases s with
    | nil => have := ro.size; simp at this
    | cons u l =>
      obtain ⟨x,c,b,g,bd,st⟩ := prepare rs (U:=U) (by omega) _ ro.turn
      have sm (i : A) : loads rs i ≤ U := by have := (loads_pack rs).bound i; omega
      have endRun := settle ro sorted st sm a z
      refine ⟨_,_,_,_,t,g,endRun,?_,by unfold offset at le; omega⟩
      intro i j
      have f := fit i j
      simp only [give] at f ⊢
      split <;> split <;> simp_all only [if_true,if_false] <;> omega

theorem transfer (q : List A) (hq : Roster k q) (scale : 2 * (total ps + z) < U) :
    Temporal A (items k U ps z) d ↔ ∃ t, offset k U ps + t ≤ d ∧ Static A ps z t := by
  refine ⟨lower q hq.nd (by rw [hq.size]; omega) scale, ?_⟩
  rintro ⟨t,le,r,a,pk,fit⟩
  obtain ⟨rs,rfl,rfl⟩ := pk.owners
  exact ((prescribed q hq a scale).mpr ⟨t,le,fit⟩).forget

def agents : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (agents n).map Fin.succ

theorem agents_ok (n : Nat) :
    (agents n).Nodup ∧ (∀ i, i ∈ agents n) ∧ (agents n).length = n := by
  induction n with
  | zero =>
    exact ⟨.nil, fun i => Fin.elim0 i, rfl⟩
  | succ n ih =>
    rw [agents]
    refine ⟨List.nodup_cons.mpr ⟨?_,?_⟩, ?_, by simp [ih.2.2]⟩
    · simp
      intro i _ eq
      have h := congrArg Fin.val eq
      simp at h
    · rw [List.Nodup,List.pairwise_map]
      exact List.Pairwise.imp (fun {i j} ne e => ne (Fin.succ_inj.mp e)) ih.1
    · intro i
      refine Fin.cases (by simp) (fun j => ?_) i
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,ih.2.1 j,rfl⟩)

theorem totalRep (n p : Nat) : total (List.replicate n p) = n*p := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [List.replicate_succ,total,ih,Nat.succ_mul,Nat.add_comm]

theorem staircaseCost (k U : Nat) :
    total (up U k) + total (down U k) = k*k*U + k*U := by
  induction k with
  | zero => simp [up,down,total]
  | succ k ih =>
    rw [up,down,total_app]
    simp only [total, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.one_mul]
    omega

theorem offset_eq (k U : Nat) (ps : List Nat) :
    offset k U ps = (k*k + ps.length*k*(k+1))*U := by
  unfold offset
  induction ps with
  | nil =>
    have le : k * U ≤ total (up U k) := by
      cases k with
      | zero => simp
      | succ k => rw [up,total_app,total]; omega
    have := staircaseCost k U
    simp only [base,List.length_nil,Nat.zero_mul,Nat.add_zero]
    omega
  | cons p ps ih =>
    rw [base,big,totalRep,List.length_cons,Nat.succ_mul ps.length k,
      Nat.add_mul _ k (k+1), ← Nat.add_assoc, Nat.add_mul _ (k*(k+1)) U, Nat.mul_assoc k (k+1) U]
    omega

/-- The full labeled claim, even for budgets below the offset. -/
theorem exactCompletion (k : Nat) (rs : List (Fin (k+1) × Nat)) (a : Fin (k+1))
    (z U budget : Nat) (scale : 2 * (total (values rs) + z) < U) :
    Completion k U rs a z budget ↔
      ∃ t, (k*k + rs.length*k*(k+1))*U + t ≤ budget ∧ Fits (give (loads rs) a z) t := by
  obtain ⟨nd,full,len⟩ := agents_ok (k+1)
  rw [prescribed _ ⟨nd,full,len⟩ a scale, offset_eq]
  simp only [values, List.length_map]

theorem allBudgets (k : Nat) (ps : List Nat) (z U budget : Nat)
    (scale : 2 * (total ps + z) < U) :
    Temporal (Fin (k+1)) (items k U ps z) budget ↔
      ∃ t, (k*k + ps.length*k*(k+1))*U + t ≤ budget ∧ Static (Fin (k+1)) ps z t := by
  obtain ⟨nd,full,len⟩ := agents_ok (k+1)
  rw [transfer _ ⟨nd,full,len⟩ scale, offset_eq]

/-- Input consists of ps.reverse followed by z. There are k+1 agents. -/
theorem exactTransfer (k : Nat) (ps : List Nat) (z U d : Nat)
    (scale : 2 * (total ps + z) < U) :
    Temporal (Fin (k+1)) (items k U ps z)
        ((k*k + ps.length*k*(k+1))*U + d) ↔ Static (Fin (k+1)) ps z d := by
  rw [← offset_eq]
  obtain ⟨nd,full,len⟩ := agents_ok (k+1)
  rw [transfer _ ⟨nd,full,len⟩ scale]
  constructor
  · rintro ⟨t,le,r,a,pk,fit⟩
    exact ⟨r,a,pk,fun i j => by have := fit i j; omega⟩
  · exact fun h => ⟨d,Nat.le_refl _,h⟩

/-- A two-agent instance at the boundary, with two equal unit goods. -/
theorem exampleYes : Temporal (Fin 2) (items 1 5 [1] 1) 15 := by
  apply (exactTransfer 1 [1] 1 5 0 (by decide)).mpr
  refine ⟨_,1,Pack.add 0 1 Pack.nil,?_⟩
  intro i j
  have all (a : Fin 2) : give (give zero (0 : Fin 2) 1) 1 1 a = 1 := by
    have cases : a = 0 ∨ a = 1 := by omega
    rcases cases with rfl | rfl <;> decide
  rw [all,all]; decide

/-- A no-instance at zero allowed residual spread. -/
theorem exampleNo : ¬Temporal (Fin 2) (items 1 7 [1] 2) 21 := by
  intro h
  obtain ⟨r,a,pk,fit⟩ := (exactTransfer 1 [1] 2 7 0 (by decide)).mp h
  let j : Fin 2 := if a = 0 then 1 else 0
  have ne : j ≠ a := by
    unfold j
    split
    · subst a; decide
    · exact Ne.symm (by assumption)
  have f := fit a j
  have bd : r j ≤ 1 := pk.bound j
  simp [give,ne] at f
  omega

theorem exampleTight : ¬Temporal (Fin 2) (items 1 5 [1] 1) 14 := by
  intro h
  obtain ⟨t,le,_⟩ := (allBudgets 1 [1] 1 5 14 (by decide)).mp h
  simp at le
  omega

#print axioms exactCompletion
#print axioms allBudgets
#print axioms exampleTight
#print axioms exampleNo
#print axioms exactTransfer
#print axioms exampleYes


/- Distinct positive values. The perturbation at position j is j.
   In the induction i goods have already arrived, so the deviation of
   an individual load from its scaled value is at most i*N. -/

def label (M : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | i, p :: ps => (M*p+(i+1)) :: label M (i+1) ps

def error (N : Nat) := N*(N*N)
def factor (N : Nat) := 2 * error N + 1
def separate (ps : List Nat) := label (factor ps.length) 0 ps

variable {M i N : Nat}

theorem memberLabel (m : p ∈ label M i ps) :
    ∃ j, i < j ∧ j ≤ i + ps.length ∧ ∃ v, p = M*v + j := by
  induction ps generalizing i with
  | nil => simp [label] at m
  | cons v ps ih =>
    rw [label] at m
    rw [List.length_cons]
    rcases List.mem_cons.mp m with e | tail
    · exact ⟨i+1,by omega,by omega,v,e⟩
    obtain ⟨j,lo,hi,val⟩ := ih tail
    exact ⟨j,by omega,by omega,val⟩

theorem distinctLabel (size : i + ps.length ≤ M) : (label M i ps).Nodup := by
  induction ps generalizing i with
  | nil => exact .nil
  | cons v ps ih =>
    rw [List.length_cons] at size
    rw [label]
    refine List.nodup_cons.mpr ⟨?_,ih (by omega)⟩
    intro m
    obtain ⟨j,lo,hi,w,e⟩ := memberLabel m
    have h := congrArg (fun a => a % M) e
    change (M*v+(i+1)) % M = (M*w+j) % M at h
    rw [Nat.mul_add_mod,Nat.mul_add_mod] at h
    by_cases hj : j = M
    · rw [hj,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at h; omega
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem separated (ps : List Nat) :
    (separate ps).Nodup ∧ (∀ p ∈ separate ps, 0 < p) ∧ (separate ps).length = ps.length := by
  unfold separate
  refine ⟨distinctLabel ?_,?_,?_⟩
  · unfold factor error
    by_cases h : ps.length = 0
    · simp [h]
    have h₁ := Nat.le_mul_of_pos_right ps.length (show 0 < ps.length by omega)
    have h₂ := Nat.le_mul_of_pos_right ps.length (show 0 < ps.length * ps.length by omega)
    omega
  · intro p m
    obtain ⟨j,lo,_,v,rfl⟩ := memberLabel m
    omega
  · suffices h : ∀ M i, (label M i ps).length = ps.length by apply h
    induction ps with
    | nil => simp [label]
    | cons _ _ ih => simp [label,ih]

def Near (M b : Nat) (x y : A → Nat) :=
  ∀ j, M*x j ≤ y j ∧ y j ≤ M*x j + b

omit [DecidableEq A] in
theorem Near.forward (g : Near M b x y) (f : Fits x d) : Fits y (M*d+b) := by
  intro i j
  have h := Nat.mul_le_mul_left M (f i j)
  rw [Nat.mul_add] at h
  have := g i
  have := g j
  omega

omit [DecidableEq A] in
theorem Near.back (g : Near M b x y) (hp : 0 < M) (f : Fits y d) :
    ∃ e, Fits x e ∧ M*e ≤ d+b := by
  refine ⟨(d+b)/M,?_,Nat.mul_div_le ..⟩
  intro i j
  have := f i j
  have := g i
  have := g j
  have h : M*x i ≤ M*x j + (d+b) := by omega
  rw [Nat.add_comm (M*x j),Nat.mul_comm M (x j)] at h
  have t : x i - x j ≤ (d+b)/M := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.sub_mul, Nat.mul_comm (x i) M]
    omega
  omega

theorem Near.next (g : Near M (i*N) x y) (a : A) (p : Nat) (le : i+1 ≤ N) :
    Near M ((i+1)*N) (give x a p) (give y a (M*p+(i+1))) := by
  intro j
  have := g j
  rw [Nat.succ_mul]
  simp only [give]
  split
  · rw [Nat.mul_add]; omega
  · omega

def Remaining (x : A → Nat) (ps : List Nat) (c : Nat) :=
  ∃ (w : A → Nat) (e t : Nat), Run x ps w e ∧ Fits w t ∧ e+t ≤ c

theorem rem_nil : Remaining x [] d ↔ Fits x d := by
  constructor
  · rintro ⟨_,_,_,g,f,le⟩
    cases g
    exact fun i j => by have := f i j; omega
  · exact fun fit => ⟨_,0,d,.nil _,fit,by omega⟩

theorem rem_cons : Remaining x (p::ps) d ↔
    ∃ (a : A) (e f : Nat), Fits x e ∧ Remaining (give x a p) ps f ∧ e+f ≤ d := by
  constructor
  · rintro ⟨w,b,t,g,fit,le⟩
    cases g with
    | @step _ _ _ e f a _ now rest =>
      exact ⟨a,e,f+t,now,⟨_,_,t,rest,fit,Nat.le_refl _⟩,by omega⟩
  · rintro ⟨a,e,f,now,⟨w,b,t,g,fit,le⟩,cost⟩
    exact ⟨w,_,t,.step a p now g,fit,by omega⟩

theorem forwardCost (g : Near M (i*N) x y) (endAt : i + ps.length = N)
    (schedule : Remaining x ps d) :
    Remaining y (label M i ps) (M*d + i*N + ps.length*(N*N)) := by
  induction ps generalizing x y i d with
  | nil =>
    simp only [label,List.length_nil,Nat.zero_mul,Nat.add_zero,rem_nil] at *
    exact g.forward schedule
  | cons p ps ih =>
    rw [List.length_cons] at endAt
    obtain ⟨a,e,f,fit,rest,le⟩ := rem_cons.mp schedule
    have tail := ih (g.next a p (by omega)) (by omega) rest
    rw [label,List.length_cons,Nat.succ_mul]
    refine rem_cons.mpr ⟨a,_,_,g.forward fit,tail,?_⟩
    have bound := Nat.mul_le_mul_left M le
    rw [Nat.mul_add] at bound
    have := Nat.mul_le_mul_right N (show i+1 ≤ N by omega)
    omega

theorem backwardCost (g : Near M (i*N) x y) (hp : 0 < M) (endAt : i + ps.length = N)
    (schedule : Remaining y (label M i ps) d) :
    ∃ e, Remaining x ps e ∧ M*e ≤ d + i*N + ps.length*(N*N) := by
  induction ps generalizing x y i d with
  | nil =>
    simp only [label,List.length_nil,Nat.zero_mul,Nat.add_zero,rem_nil] at *
    exact g.back hp schedule
  | cons p ps ih =>
    rw [List.length_cons] at endAt
    rw [label] at schedule
    obtain ⟨a,e,f,fit,rest,le⟩ := rem_cons.mp schedule
    obtain ⟨v,fv,bv⟩ := g.back hp fit
    obtain ⟨w,fw,bw⟩ := ih (g.next a p (by omega)) (by omega) rest
    refine ⟨v+w,rem_cons.mpr ⟨a,v,w,fv,fw,Nat.le_refl _⟩,?_⟩
    rw [Nat.mul_add,List.length_cons,Nat.succ_mul]
    have := Nat.mul_le_mul_right N (show i+1 ≤ N by omega)
    omega

theorem distinctDecision (A : Type) [DecidableEq A] (ps : List Nat) (d : Nat) :
    Temporal A (separate ps) (factor ps.length * d + error ps.length) ↔ Temporal A ps d := by
  let N := ps.length
  let M := factor N
  have hp : 0 < M := by unfold M factor; omega
  have g : Near M (0*N) (zero : A → Nat) zero := by simp [Near,zero]
  constructor
  · intro h
    obtain ⟨e,rem,le⟩ := backwardCost (ps:=ps) g hp (by simp [N]) h
    have he : e ≤ d := by
      apply Classical.byContradiction
      intro ng
      have mul := Nat.mul_le_mul_left M (show d+1 ≤ e by omega)
      rw [Nat.mul_add, Nat.mul_one] at mul
      change M*e ≤ M*d + error N + 0*N + N*(N*N) at le
      have val : M = 2 * error N + 1 := rfl
      rw [Nat.zero_mul, Nat.add_zero] at le
      change M*e ≤ M*d + error N + error N at le
      omega
    obtain ⟨w,c,t,r,f,b⟩ := rem
    exact ⟨w,c,t,r,f,by omega⟩
  · intro h
    have sched := forwardCost (ps:=ps) (d:=d) g (by simp [N]) h
    rw [Nat.zero_mul,Nat.add_zero] at sched
    exact sched

#print axioms separated
#print axioms distinctDecision


/- Reduction from ordinary two-way Partition. A Split sends each input
   occurrence to exactly one of two totals. Lists are processed tail first. -/
inductive Split : List Nat → Nat → Nat → Prop
  | nil : Split [] 0 0
  | left {xs v w} (p : Nat) : Split xs v w → Split (p::xs) (v+p) w
  | right {xs v w} (p : Nat) : Split xs v w → Split (p::xs) v (w+p)

def Partition (xs : List Nat) := ∃ t, Split xs t t

def doubled (xs : List Nat) := xs.map (fun p => 2*p)

def pad (xs : List Nat) : Nat → List Nat
  | 0 => doubled xs
  | k+1 => total xs :: pad xs k

theorem Split.sum {u v : Nat} (s : Split ps u v) : total ps = u+v := by
  induction s with
  | nil => rfl
  | left _ _ ih => rw [total,ih]; omega
  | right _ _ ih => rw [total,ih]; omega

theorem padTotal (xs : List Nat) (k : Nat) : total (pad xs k) = (k+2)*total xs := by
  induction k with
  | zero =>
    rw [pad]
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      change 2*p + total (doubled ps) = 2 * (p + total ps)
      rw [ih]; omega
  | succ k ih =>
    rw [pad,total,ih,show k+1+2=(k+2)+1 by omega,Nat.succ_mul (k+2),Nat.add_comm]

def pair (a b : A) (u v : Nat) := fun j => if j = a then u else if j = b then v else 0

theorem Split.scale {a b : A} (ne : a ≠ b) {v w : Nat} (h : Split ps v w) :
    Pack (doubled ps) (pair a b (2*v) (2*w)) := by
  induction h with
  | nil =>
    have eq : pair a b (2*0) (2*0) = zero := by funext; simp [pair,zero]
    rw [eq]; exact .nil
  | @left xs v w p _ ih =>
    have eq : pair a b (2*(v+p)) (2*w) = give (pair a b (2*v) (2*w)) a (2*p) := by
      funext j
      simp only [pair,give,Nat.mul_add]
      split <;> rfl
    rw [eq]; exact .add a (2*p) ih
  | @right xs v w p _ ih =>
    have eq : pair a b (2*v) (2*(w+p)) = give (pair a b (2*v) (2*w)) b (2*p) := by
      funext j
      by_cases ha : j = a
      · simp [ha,pair,give,ne]
      · simp [pair,give,ha,Nat.mul_add]; split <;> rfl
    rw [eq]; exact .add b (2*p) ih

theorem unscale {a b : A} (ne : a ≠ b) (h : Pack (doubled ps) x)
    (out : ∀ j, j ≠ a → j ≠ b → x j = 0) :
    ∃ v w, Split ps v w ∧ x a = 2*v ∧ x b = 2*w := by
  induction ps generalizing x with
  | nil =>
    cases h
    exact ⟨0,0,.nil,rfl,rfl⟩
  | cons p ps ih =>
    cases h with
    | @add _ y j _ h =>
      have oy (i : A) (ia : i ≠ a) (ib : i ≠ b) : y i = 0 := by
        have h₁ := out i ia ib
        simp only [give] at h₁
        split at h₁ <;> omega
      obtain ⟨v,w,s,e,f⟩ := ih h oy
      by_cases ja : j = a
      · subst j
        exact ⟨_,_,.left p s,by simp [give,e,Nat.mul_add],by simp [give,ne.symm,f]⟩
      by_cases jb : j = b
      · subst j
        exact ⟨_,_,.right p s,by simp [give,ne,e],by simp [give,f,Nat.mul_add]⟩
      have hz := out j ja jb
      simp [give] at hz
      have zp : p = 0 := by omega
      exact ⟨_,_,.left p s,by simp [give,Ne.symm ja,e,zp],by simp [give,Ne.symm jb,f]⟩

def fill (l : List A) (T : Nat) := fun i => if i ∈ l then T else 0

theorem peel (xs : List Nat) (positive : 0 < total xs) (k : Nat)
    (l : List A) (nd : l.Nodup) (len : l.length = k+2) :
    Pack (pad xs k) (fill l (total xs)) ↔ Partition xs := by
  induction k generalizing l with
  | zero =>
    match l with
    | [] => simp at len
    | [_] => simp at len
    | a::b::t =>
      have et : t = [] := by simpa using len
      subst t
      have ne : a ≠ b := by simpa using nd
      rw [pad]
      constructor
      · intro h
        obtain ⟨v,w,s,e,f⟩ := unscale ne h (by intro j ja jb; simp [fill,ja,jb])
        simp [fill] at e f
        have eq : v = w := by omega
        subst w; exact ⟨v,s⟩
      · rintro ⟨v,h⟩
        have e : fill [a,b] (total xs) = pair a b (2*v) (2*v) := by
          funext i
          have sum := h.sum
          by_cases ha : i = a
          · simp [fill,pair,ha]; omega
          · simp [fill,pair,ha]; split <;> omega
        rw [e]; exact h.scale ne
  | succ k ih =>
    rw [pad]
    constructor
    · intro h
      obtain ⟨x,a,g,eq⟩ : ∃ (x : A → Nat) (a : A), Pack (pad xs k) x ∧
          give x a (total xs) = fill l (total xs) := by
        generalize e : fill l (total xs) = y at h
        cases h with
        | add a p pk => exact ⟨_,a,pk,rfl⟩
      have atA := congrFun eq a
      simp only [give,if_true,fill] at atA
      have ma : a ∈ l := by by_cases m : a ∈ l; exact m; rw [if_neg m] at atA; omega
      rw [if_pos ma] at atA
      obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp ma
      simp only [List.Nodup,List.pairwise_append,List.pairwise_cons] at nd
      have sub : (s ++ t).Nodup := List.pairwise_append.mpr
        ⟨nd.1, nd.2.1.2, fun i hi j hj => nd.2.2 i hi j (by simp [hj])⟩
      have ns : a ∉ s := fun m => nd.2.2 a m a (by simp) rfl
      have nt : a ∉ t := fun m => nd.2.1.1 a m rfl
      have e : x = fill (s ++ t) (total xs) := by
        funext i
        by_cases ia : i = a
        · simp [ia,fill,ns,nt]; omega
        · simpa [give,ia,fill] using congrFun eq i
      rw [e] at g
      simp only [List.length_append,List.length_cons] at len
      exact (ih _ sub (by rw [List.length_append]; omega)).mp g
    · intro yes
      cases l with
      | nil => simp at len
      | cons a l =>
        obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
        have g := (ih l nl (by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using len)).mpr yes
        have e : fill (a::l) (total xs) = give (fill l (total xs)) a (total xs) := by
          funext j
          by_cases ja : j = a
          · simp [ja,give,fill,na]
          · simp [ja,give,fill]
        rw [e]; exact .add a _ g


omit [DecidableEq A] in
theorem total_const (l : List A) (T : Nat) :
    total (l.map (fun _ => T)) = l.length*T := by
  rw [List.map_const',totalRep]

theorem sum_give (l : List A) (nd : l.Nodup) (a : A) (ma : a ∈ l) (x : A → Nat) (p : Nat) :
    total (l.map (give x a p)) = total (l.map x) + p := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨nj,nl⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,total]
    by_cases e : j = a
    · subst j
      have tail : l.map (give x a p) = l.map x :=
        List.map_congr_left (fun i hi => by
          have ne : i ≠ a := by rintro rfl; contradiction
          simp [give,ne])
      rw [tail]; simp [give]; omega
    · rw [ih nl ((List.mem_cons.mp ma).resolve_left (Ne.symm e))]
      simp [give,e,Nat.add_assoc]

theorem Pack.sum (h : Pack ps x) (q : List A) (ro : Roster k q) :
    total (q.map x) = total ps := by
  induction h with
  | nil => simpa [total] using total_const q 0
  | add a p _ ih => rw [sum_give q ro.nd a (ro.full a),ih,total,Nat.add_comm]

theorem staticPad (q : List A) (ro : Roster (k+1) q) {xs : List Nat}
    (positive : 0 < total xs) (shape : pad xs k = z::ps) :
    Static A ps z 0 ↔ Partition xs := by
  have result := peel xs positive k q ro.nd ro.size
  rw [shape] at result
  rw [← result]
  have eq : fill q (total xs) = fun _ => total xs := by
    funext i; simp [fill,ro.full i]
  rw [eq]
  constructor
  · rintro ⟨r,a,h,f⟩
    have same : give r a z = fun _ => give r a z a := by
      funext i
      have := f i a
      have := f a i
      omega
    have pk := h.add a z
    have sm := pk.sum q ro
    rw [same,total_const,ro.size,← shape,padTotal] at sm
    have val : give r a z a = total xs :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < k+2) sm
    rw [same,val] at pk
    exact pk
  · intro h
    generalize e : (fun _ : A => total xs) = y at h
    cases h with
    | add a p pk =>
      refine ⟨_,a,pk,?_⟩
      rw [← e]
      exact fun i j => Nat.le_refl _

/-- Unperturbed output, with n=k+2. Since the padded input is stored
    newest first, its head is the last of the original goods. -/
def build (k : Nat) : List Nat → List Nat × Nat
  | [] => ([],0)
  | z :: ps =>
    let U := 2*(total ps + z) + 1
    (items (k+1) U ps z, offset (k+1) U ps)

def reduce (k : Nat) (xs : List Nat) : List Nat × Nat :=
  let out := build k (pad xs k)
  (separate out.1, factor out.1.length * out.2 + error out.1.length)

theorem reduction (k : Nat) (xs : List Nat) (positive : 0 < total xs) :
    (reduce k xs).1.Nodup ∧ (∀ v ∈ (reduce k xs).1, 0 < v) ∧
    (Temporal (Fin (k+2)) (reduce k xs).1 (reduce k xs).2 ↔ Partition xs) := by
  let out := build k (pad xs k)
  have prop := separated out.1
  refine ⟨prop.1,prop.2.1,?_⟩
  apply (distinctDecision (Fin (k+2)) out.1 out.2).trans
  unfold out
  cases shape : pad xs k with
  | nil =>
    have sum := padTotal xs k
    rw [shape,total] at sum
    have := Nat.mul_pos (show 0 < k+2 by omega) positive
    omega
  | cons z ps =>
    let U := 2*(total ps+z)+1
    have scale : 2*(total ps+z) < U := Nat.lt_succ_self _
    obtain ⟨nd,full,len⟩ := agents_ok (k+2)
    have ro : Roster (k+1) (agents (k+2)) := ⟨nd,full,len⟩
    change Temporal (Fin (k+2)) (items (k+1) U ps z) (offset (k+1) U ps) ↔ _
    rw [offset_eq]
    exact (exactTransfer (k+1) ps z U 0 scale).trans (staticPad _ ro positive shape)

#print axioms reduction

end Transfer
