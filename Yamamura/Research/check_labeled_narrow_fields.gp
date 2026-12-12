/* PARI/GP 2.17: the class group need only be an odd-order quotient.
   Unit signatures are certified independently in check_labeled_unit_cut.py. */
default(parisizemax,260000000);
L=[[127,9,1],[151,5,1],[631,7,1],[641,5,11],[673,7,1],[911,5,1],[953,7,71]];
for(i=1,#L,q=L[i][1];m=L[i][2];h=L[i][3];P=polsubcyclo(q,m);B=bnfinit(P,1);if(B.clgp[1]!=h||h%2!=1||bnfcertify(B,1)!=1,error("ordinary quotient certificate failed"));print("Certified odd class quotient",q," ",m," order divides ",h));
quit
