from fractions import Fraction as F
import math
G=1/(102-F(1,2)-10000*F(1,10000)/F(101,100));print('aG',float(95*G),'trap level',-math.exp(-.1)*math.log(1-95/102*(1-math.exp(-5.1))),'needs >2')
p=[F(0)]+[F(9,10)*F(97,100)**j/j for j in range(1,120)];b=[F(0)]*120
for n in range(1,120):b[n]=p[n]+F(49,100)*sum((p[j]*b[n-j] for j in range(1,n)),F(0))
print('order 119 ratio >=',float(b[119]/6060))
