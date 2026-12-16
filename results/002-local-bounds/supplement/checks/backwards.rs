// Stress check for B=3^(K-1) only. Negative powers, two complete periods,
// rank diameter instead of time diameter, no restriction on where a run starts.
// Dump every retained label with all its hits. No third-party crates.
use std::{env,io::{self,Write},thread,sync::atomic::{AtomicUsize,Ordering}};
#[derive(Copy,Clone)]
struct Entry { rank:u32, q:u64, scale:u64 }
type Child = [Vec<Entry>;3];
struct Test {
    h:u32, d:u32, roots:usize, trits:u128, low:u128, cut:u128,
    span:u32, offsets:Vec<(u32,u128)>, needed:usize
}
fn clean(mut v:u128)->bool {
    while v>0 { if v%3==2 {return false} v/=3; } true
}
fn setup(k:u32,d:u32,h:u32,needed:usize)->Test {
    assert!(k>0 && k<=15 && k<=d && d<=21 && d<=h && h<=57 && h%2==1 && h-d<=36 && d-k<=8);
    assert!(needed>=2 && needed<=6);
    let period=3u32.pow(k-1);
    let (trits,low,cut)=(3u128.pow(h),3u128.pow(k),3u128.pow(d));
    let mut a=1u128;
    let mut offsets=vec![];
    for i in 0..2*period {
        if clean(a%low) { offsets.push((i,a)) }
        // trits = -1 mod 4, so division is exact and returns a residue < trits.
        let new=(a+(a%4)*trits)/4;
        assert_eq!(new*4%trits,a);
        a=new;
    }
    let span=1u32<<(k-1);
    assert_eq!(offsets.len(),2*span as usize);
    for i in 0..span as usize {
        assert_eq!(offsets[i].0+period,offsets[i+span as usize].0);
    }
    Test {h,d,roots:3usize.pow(d-k),trits,low,cut,span,offsets,needed}
}
#[inline]
fn go(t:&Test, x:u128, m:u128, a:&[Entry], buffers:&mut [Child], log:&mut Vec<u8>){
    if a.len()<t.needed {return}
    if !a.windows(t.needed).any(|w| w[t.needed-1].rank<=w[0].rank+t.span) {return}
    if m==t.trits {
        write!(log,"hit {}",x).unwrap();
        for v in a {write!(log," {}",t.offsets[v.rank as usize].0).unwrap();}
        writeln!(log).unwrap();
        return
    }
    let (next,tail)=buffers.split_first_mut().unwrap();
    for v in next.iter_mut(){v.clear();}
    for r in a {
        // For inverse powers the slope is again 1 mod 3. Omit exactly
        // the child with a 2. Do not remove positions near either end.
        let (i,j)=match r.q%3 {0=>(0,1),1=>(0,2),_=>(1,2)};
        next[i].push(Entry{q:(r.q+i as u64*r.scale)/3,..*r});
        next[j].push(Entry{q:(r.q+j as u64*r.scale)/3,..*r});
    }
    for (i,v) in next.iter().enumerate() {
        if v.len()>=t.needed {go(t,x+m*i as u128,3*m,v,tail,log);}
    }
}
fn root(t:&Test,id:usize)->Vec<u8>{
    let factor=1+t.low*id as u128;
    let mut a=Vec::new();
    for (j,(_,power)) in t.offsets.iter().enumerate() {
        let value=power*factor%t.trits;
        if clean(value%t.cut) {
            let scale=power%(t.trits/t.cut);
            assert!(t.h==t.d || scale%3==1);
            a.push(Entry{rank:j as u32,q:(value/t.cut) as u64,scale:scale as u64});
        }
    }
    let mut buffers:Vec<Child>=(t.d..t.h).map(|_|Default::default()).collect();
    let mut log=Vec::new();
    writeln!(log,"group {}",id).unwrap();
    go(t,factor,t.cut,&a,&mut buffers,&mut log);
    log
}
fn main(){
    let v:Vec<u32>=env::args().skip(1).map(|s|s.parse().unwrap()).collect();
    let [k,d,h,c,n]=v[..] else {panic!("K D H target threads")};
    assert!((1..=10).contains(&n));
    let t=&setup(k,d,h,c as usize);
    let cursor=&AtomicUsize::new(0);
    let mut logs=thread::scope(|scope|{
        let mut work=vec![];
        for _ in 0..n {work.push(scope.spawn(move||{
            let mut rows=vec![];
            loop{
                let i=cursor.fetch_add(1,Ordering::Relaxed);
                if i>=t.roots{break}
                rows.push((i,root(t,i)));
                if i%40==0 {eprintln!("computed group {} of {}",i+1,t.roots);}
            }
            rows
        }));}
        work.into_iter().flat_map(|j|j.join().unwrap()).collect::<Vec<_>>()
    });
    logs.sort_by_key(|r|r.0);
    assert_eq!(logs.len(),t.roots);
    let mut out=io::BufWriter::new(io::stdout().lock());
    for (i,(j,row)) in logs.iter().enumerate(){
        assert_eq!(i,*j); out.write_all(row).unwrap();
    }
    writeln!(out,"end").unwrap();out.flush().unwrap();
}
