import OddValuation17.Certificate024

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk200 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1333 D) D)) D) D) (E (J 1363 D) D)) D) D) (E (J 1393 D) D)) (E (J 1405 D) D)) D) D) (E (J 1439 D) D)) D) D) (E (J 1475 D) D)) D) D) D) D) (E (J 1543 D) D)) D) D) (E (J 1587 D) D)) (E (J 1603 D) D)) D) D) (E (J 1651 D) D)) D) D) (E (J 1705 D) D)) D) D) D) D) (E (J 1807 D) D)) D) D) (E (J 1875 D) D)) D) D) D) D) D) D) D) D) (E (J 2129 D) D)) (E (J 2163 D) D)) D) D) D) D) D) (E (J 2397 D) D)) D) D) (E (J 2539 D) D)) D) (E (J 2647 D) D)) D) D) D) (E (J 2895 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk200 : (State.search 33235 44208 491 2).Closed :=
  checkCertificate_sound cert_chunk200 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk201 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 1445 1842 53 3) chunk194) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 85 D) D))) D) (E (J 87 D) (E (J 89 D) D))) D) D) (E (J 97 D) (E (J 99 D) D))) (E (J 101 D) (E (J 103 D) D))) D) (E (J 109 D) (E (J 113 D) D))) D) D) (E (J 131 D) (E (J 135 D) D))) (E (J 141 D) (E (J 147 D) D))) D) D) (E (J 193 D) (E (J 205 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 209 D) D)) D) D) D))) D) (S (State.power 1445 1842 43 1 2) chunk195)) (S (State.power 1445 1842 41 1 2) chunk196)) D) (S (State.power 1445 1842 37 1 2) chunk197)) D) D) (S (State.power 1445 1842 31 1 2) chunk198)) (S (State.power 1445 1842 29 1 2) chunk199)) D) D) (E (J 419 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 33235 44208 491 2) chunk200) D) (E (J 3043 D) D)) D) D) D) (E (J 3397 D) D)) D) D) D) D) D) (E (J 4153 D) D)) D) (E (J 4497 D) D)) (E (J 4695 D) D)) D) (E (J 5153 D) D)) D) D) D) (E (J 6445 D) D)) D) D) (E (J 7995 D) D)) D) (E (J 9565 D) D)) D) D) (E (J 13689 D) D)) (E (J 16037 D) D)) D) D) D) D) (E (J 135701 D) D))) (E (J 1753 D) (E (J 2035 D) (E (J 2049 D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk201 : (State.search 1445 1842 23 3).Closed :=
  checkCertificate_sound cert_chunk201 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk202 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 73 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 101 D) D)) (E (J 107 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 113 D) D)) D) D) (E (J 135 D) D)) (E (J 145 D) D)) D) D) (E (J 199 D) D)) D) D) (E (P D D) D))) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 143 D) D)) D) D) (E (J 181 D) D)) (E (J 201 D) D)) D) D) (E (J 325 D) D)) D) D) (E (J 1419 D) (E (J 3819 D) D)))) (E (J 45 (P (P (P (P D (E (J 393 D) D)) D) D) (E (J 5663 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk202 : (State.search 24565 31320 43 3).Closed :=
  checkCertificate_sound cert_chunk202 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk203 : Certificate := (P (P (P (S (State.search 24565 31320 43 3) chunk202) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) (E (J 227 D) D)) (E (J 259 D) D)) D) D) (E (J 511 D) D)) D) D)) (E (J 49 (P (P (P D D) (E (J 725 D) D)) D)) D))) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 145 D) D)) D) D) (E (J 163 D) D)) D) (E (J 181 D) D)) D) D) (E (J 223 D) D)) (E (J 243 D) D)) D) (E (J 305 D) D)) D) D) (E (J 549 D) D)) (E (J 785 D) D)) D) D)) (E (J 57 (P D (E (J 1781 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk203 : (State.search 24565 31320 37 3).Closed :=
  checkCertificate_sound cert_chunk203 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk204 : Certificate := (P (P (P (P (S (State.search 24565 31320 37 3) chunk203) D) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 155 D) D)) (E (J 157 D) D)) D) D) D) D) (E (J 171 D) D)) (E (J 175 D) D)) D) D) (E (J 185 D) D)) D) (E (J 193 D) D)) D) D) D) D) D) D) (E (J 239 D) D)) D) (E (J 259 D) D)) (E (J 271 D) D)) D) (E (J 299 D) D)) (E (J 317 D) D)) D) (E (J 365 D) D)) D) D) D) (E (J 547 D) D)) D) D) (E (J 977 D) D)) D) (E (J 2379 D) D)) D)) (E (J 81 D) D))) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 187 D) D)) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 205 D) D)) D) (E (J 211 D) D)) D) D) (E (J 221 D) D)) D) D) (E (J 235 D) D)) (E (J 241 D) D)) D) D) D) D) (E (J 271 D) D)) (E (J 279 D) D)) D) D) (E (J 307 D) D)) D) (E (J 333 D) D)) D) D) D) D) D) D) (E (J 491 D) D)) D) (E (J 583 D) D)) (E (J 647 D) D)) D) (E (J 843 D) D)) (E (J 1005 D) D)) D) (E (J 1695 D) D)) D) D)) (E (J 101 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk204 : (State.search 24565 31320 29 3).Closed :=
  checkCertificate_sound cert_chunk204 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk205 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 85 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) D) (E (J 101 D) D)) (E (J 107 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 113 D) D)) D) D) (E (J 135 D) D)) (E (J 145 D) D)) D) D) (E (J 199 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 143 D) D)) D) D) (E (J 181 D) D)) (E (J 201 D) D)) D) D) (E (J 327 D) D)) D) D) (E (J 1441 D) D))) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) (E (J 227 D) D)) (E (J 261 D) D)) D) D) (E (J 513 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk205 : (State.search 417605 532446 41 3).Closed :=
  checkCertificate_sound cert_chunk205 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk206 : Certificate := (P (P (P (S (State.search 5 6 23 4) chunk164) D) (E (P (P (P (P (S (State.search 95 120 29 3) chunk170) D) D) (E (J 85 (P (P (S (State.search 2185 2880 91 2) chunk171) (E (J 2991 D) (E (J 4773 D) D))) D)) (S (State.power 95 120 23 2 2) chunk172))) D) (E (P (P (P (P (P (P (P (P (S (State.search 1805 2286 37 3) chunk174) D) D) (S (State.power 1805 2286 31 1 2) chunk175)) (S (State.power 1805 2286 29 1 2) chunk176)) D) D) (S (State.power 1805 2286 23 1 2) chunk177)) D) (E (P (S (State.search 34295 43440 23 3) chunk180) D) (E (P (P (P (P (P (P (P (P (S (State.search 651605 825366 37 3) chunk181) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P D (E (J 179 D) D)) D) (E (J 211 D) D)) D) D) (E (J 303 D) D)) (E (J 365 D) D)) D) D) (E (J 1173 D) D)) D)) D)) (E (J 55 (P (P (P (P (P (P (P (P D (E (J 293 D) D)) D) (E (J 387 D) D)) D) D) (E (J 883 D) D)) (E (J 1709 D) D)) D)) D)) D) D) (E (J 113 D) (E (J 143 D) D))) D) (E (P (P (P D D) (E (J 113 D) D)) D) D)))))) (E (S (State.search 85 108 19 3) chunk193) (E (J 21 (S (State.search 1445 1842 23 3) chunk201)) (E (J 21 (P (P (P (S (State.search 24565 31320 29 3) chunk204) D) D) (E (J 455 D) (E (J 2641 D) (E (J 3335 D) D))))) (E (J 21 (P (P (P (P (P (P (P (P (P (S (State.search 417605 532446 41 3) chunk205) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 223 D) D)) (E (J 245 D) D)) D) (E (J 307 D) D)) D) D) (E (J 553 D) D)) (E (J 793 D) D)) D) D)) D)) D) D) (E (J 75 (P (P (P D D) (E (J 2443 D) D)) D)) D)) (E (J 91 D) D)) D) D) (E (J 457 D) (E (J 2723 D) D)))) (E (J 21 (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 457 D) D))) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk206 : (State.search 5 6 17 4).Closed :=
  checkCertificate_sound cert_chunk206 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk207 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 101 D) (E (J 103 D) D))) D) D) D) (E (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D (E (J 105 D) D))) (E (J 105 D) (E (J 107 D) D))) D) (E (J 111 D) (E (J 111 D) D))) D) D) D) (E (J 123 D) (E (J 125 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 125 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) (E (J 111 D) D))) (E (J 113 D) (E (J 115 D) D))) D) (E (J 119 D) (E (J 119 D) D))) D) D) D) (E (J 133 D) (E (J 135 D) D))) D) D) (E (J 149 D) (E (J 153 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 135 D) D)) D) D) (E (J 153 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk207 : (State.search 65 84 79 3).Closed :=
  checkCertificate_sound cert_chunk207 _ (by decide +kernel)

end OddValuation17
