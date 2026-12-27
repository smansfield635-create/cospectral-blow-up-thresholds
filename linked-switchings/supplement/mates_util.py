import subprocess
def can(gs): return subprocess.run(['nauty-labelg','-qg'],input='\n'.join(gs)+'\n',capture_output=True,text=True).stdout.split()
def enc(H,n):
    b=[1 if (i,j) in H else 0 for j in range(n) for i in range(j)]; b+=[0]*(-len(b)%6)
    return chr(63+n)+''.join(chr(63+int(''.join(map(str,b[i:i+6])),2)) for i in range(0,len(b),6))
