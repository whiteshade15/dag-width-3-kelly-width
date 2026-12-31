# s_i=0..2, a_i=3..5, S_i={6+2i,7+2i}
n=12;A=[set() for _ in range(n)]
for i in range(3):
    A[i]=set(range(n))-{i}
    A[3+i]={(i+1)%3, 3+(i+1)%3}          # a_i -> s_{i+1}, a_{i+1}
    u,v=6+2*i,7+2*i
    for x,y in((u,v),(v,u)):A[x]={i,3+i,3+(i-1)%3,y}
print(n,*[sum(1<<x for x in s) for s in A])
