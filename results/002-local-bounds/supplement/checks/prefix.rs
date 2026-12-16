// Audit, no imports from the release. Build with rustc -O -C overflow-checks=yes.
// Operate on the actual least significant word of the FIRST qualifying power.
// 'gap' also expands every offending triple in Ullberg's combined condition.
// No block split, moving origin, period, grouped labels or Taylor formulas.
use std::io::{self, Write};
#[derive(Clone, Copy)]
struct Shift { a:u32, p:u128, q:u128 }

struct Check<W:Write> {
    gap:bool, stop:usize,
    // Number of exceptional prefixes by width, and number with four or more hits.
    any:[u64;64], count:[u64;64], out:W
}
impl<W:Write> Check<W>{
    fn visit(&mut self, x:u128, place:u128, k:usize, rows:&[Shift], scratch:&mut [Vec<Shift>]) {
        let four=rows.len()>=3;
        if !four {
            if !self.gap || rows.len()!=2 {return}
            let left=rows[0].a;
            let right=rows[1].a-left;
            if (left==2) ^ (right==2) {return}
        }
        self.any[k]+=1;
        if four {self.count[k]+=1}
        if (four && k>=57) || k==self.stop {
            write!(self.out,"{} {}",k,x).unwrap();
            for t in rows {write!(self.out," {}",t.a).unwrap()}
            writeln!(self.out).unwrap();
        }
        if k==self.stop {return}
        let (next,tmp)=scratch.split_first_mut().unwrap();
        for b in 0..=1 {
            next.clear();
            for &r in rows {
                let y=r.q+b*r.p;
                if y%3<2 {next.push(Shift{q:y/3,..r})}
            }
            self.visit(x+b*place,3*place,k+1,next,tmp);
        }
    }
}
fn main(){
    let args:Vec<_>=std::env::args().collect();
    assert_eq!(args.len(),4);
    let span:u32=args[1].parse().unwrap();
    let stop:usize=args[2].parse().unwrap();
    assert!((1..=63).contains(&stop) && (2..=250000).contains(&span));
    assert!(args[3]=="gap" || args[3]=="count");
    let mut job=Check{gap:args[3]=="gap",stop,any:[0;64],count:[0;64],
                      out:io::BufWriter::new(io::stdout().lock())};
    let modulus=3u128.pow(stop as u32);
    let mut rows=Vec::new();
    let mut p=1u128;
    for a in 1..=span {
        p=(p+p)%modulus;
        if p%3==1 {rows.push(Shift{a,p,q:p/3})}
    }
    assert_eq!(rows.len() as u32,span/2);
    job.visit(1,3,1,&rows,&mut vec![Vec::new();stop]);
    job.out.flush().unwrap();
    for i in 1..=stop {eprintln!("{} {} {}",i,job.any[i],job.count[i]);}
}
