import OddValuation17.Certificate012

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk104 : Certificate := (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P D D) (E (J 39 D) (E (J 39 D) (E (J 39 D) D)))) (E (P (P (P D D) D) (E (J 41 D) (E (J 41 D) D))) (E (P D (E (J 41 D) D)) D)))) D) D) (E (P (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P (P D D) D) (E (J 41 D) (E (J 43 D) D))) (E (P (P (P D D) D) (E (J 43 D) D)) D))) D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 41 D) D)) D)) D) D) D)))) D) (E (P (S (State.search 6517 8000 23 3) chunk102) D) (E (P (S (State.search 123823 152400 23 3) chunk103) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 47 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E D D)) (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) (E (J 69 D) D)) D)) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) (E (J 69 D) D)) (E (J 75 D) D)) D) (E (J 93 D) D)) D) D) (E (J 179 D) D)) (E (J 291 D) D)) D)) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk104 : (State.search 343 400 19 4).Closed :=
  checkCertificate_sound cert_chunk104 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk105 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P D (E (J 45 D) (E (J 45 D) D))) (E (J 47 D) (E (J 49 D) D))) D) (E (J 53 D) (E (J 57 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) (E (J 57 D) D)) D) D) (E (P D D) D)))) (E (P (P (P (P (P (P (P (P D D) (E (J 49 D) (E (J 51 D) D))) (E (J 53 D) (E (J 55 D) D))) D) (E (J 61 D) (E (J 63 D) D))) D) D) (E (J 89 D) (E (J 99 D) (E (J 99 D) D)))) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 65 D) D)) D) D) (E (J 99 D) (E (J 111 D) D))) (E (P (P (P D D) D) (E (J 99 D) D)) D)))) D) D) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 75 D) (E (J 79 D) D))) D) (E (J 89 D) (E (J 93 D) D))) (E (J 99 D) (E (J 105 D) D))) D) (E (J 131 D) (E (J 145 D) D))) D) D) (E (J 403 D) (E (J 679 D) (E (J 693 D) D)))) (E (J 3045 D) D))) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 87 D) D)) D) (E (J 105 D) D)) (E (J 119 D) D)) D) (E (J 173 D) (E (J 197 D) D))) D) D) (E (J 1489 D) D))) (E (J 29 (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) (E (J 121 D) D)) D) (E (J 175 D) D)) D) D) (E (J 1687 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk105 : (State.search 5831 7200 23 3).Closed :=
  checkCertificate_sound cert_chunk105 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk106 : Certificate := (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) (E (J 85 D) D))) (E (J 87 D) (E (J 87 D) D))) D) (E (J 93 D) (E (J 95 D) D))) D) D) (E (J 107 D) (E (J 111 D) D))) (E (J 115 D) (E (J 119 D) D))) D) D) (E (J 147 D) (E (J 155 D) D))) D) D) (E (J 225 D) (E (J 249 D) D))) D) (E (J 399 D) (E (J 505 D) D))) (E (J 715 D) (E (J 1221 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) (E (J 123 D) D)) D) D) (E (J 151 D) D)) (E (J 165 D) D)) D) D) (E (J 239 D) D)) D) D) (E (J 551 D) D)) D)) (E (J 43 (P (P (P (P (P (P D D) (E (J 247 D) D)) D) D) (E (J 595 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk106 : (State.power 5831 7200 19 1 2).Closed :=
  checkCertificate_sound cert_chunk106 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk107 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 43 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 65 D) (E (J 69 D) D))) D) D) (E (P (P (P (P (P D (E (J 59 D) D)) D) (E (J 71 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 77 D) (E (J 81 D) D))) D) D) (E (J 127 D) (E (J 145 D) D))) (E (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 69 D) D)) D) (E (J 85 D) D)) D) D) (E (J 149 D) D)) D))) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 71 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) (E (J 125 D) D)) (E (J 145 D) (E (J 159 D) D))) D) (E (J 233 D) (E (J 279 D) D))) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 161 D) D)) (E (J 197 D) D)) D) (E (J 401 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk107 : (State.search 99127 122800 23 3).Closed :=
  checkCertificate_sound cert_chunk107 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk108 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 43 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 67 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 61 D) D)) (E (J 65 D) D)) D) (E (J 77 D) D)) D) D) (E (J 129 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) D) D) (E (J 103 D) D)) D) (E (J 127 D) D)) (E (J 149 D) D)) D) (E (J 243 D) D)) D) D)) D)) D) (E (J 43 (P (P (P (P (P (P (P (P D (E (J 191 D) D)) D) D) (E (J 299 D) D)) D) D) (E (J 1011 D) D)) D)) (E (J 51 D) D))) (E (P D (E (J 43 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk108 : (State.power 343 400 17 3 3).Closed :=
  checkCertificate_sound cert_chunk108 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk109 : Certificate := (P (P (P (P (P (P D (E (P (P D D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P D (E (J 55 D) (E (J 55 D) D))) D) D) (E (J 63 D) (E (J 65 D) D))) D) (E (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 65 D) D)) D) D))) (E (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 59 D) D))) D) D) (E (J 67 D) (E (J 69 D) D))) D) (E (J 77 D) (E (J 81 D) D))) (E (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 81 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) (E (J 61 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 83 D) (E (J 85 D) D))) D) (E (J 97 D) (E (J 103 D) D))) (E (J 109 D) (E (J 117 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 87 D) D)) D) (E (J 105 D) D)) (E (J 119 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk109 : (State.search 4459 5600 37 3).Closed :=
  checkCertificate_sound cert_chunk109 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk110 : Certificate := (P (P (P (P (S (State.search 4459 5600 37 3) chunk109) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) (E (J 77 D) D))) D) D) (E (J 85 D) (E (J 85 D) D))) (E (J 89 D) (E (J 91 D) D))) D) D) (E (J 105 D) (E (J 109 (P D D)) D))) D) D) (E (J 141 D) (E (J 151 D) D))) D) (E (J 195 D) (E (J 219 D) D))) (E (J 249 D) (E (J 293 D) D))) D) (E (J 703 D) (E (J 1403 D) D)))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 165 D) D)) D) (E (J 243 D) D)) (E (J 335 D) D)) D) (E (J 2407 D) D))) (E (J 35 (P D (E (J 2611 D) D))) D)))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) (E (J 81 D) D))) (E (J 83 D) (E (J 85 D) D))) D) (E (J 89 D) (E (J 91 D) D))) D) D) (E (J 103 D) (E (J 105 D) D))) (E (J 109 D) (E (J 113 D) D))) D) D) (E (J 137 D) (E (J 145 D) D))) D) D) (E (J 205 D) (E (J 225 D) D))) D) (E (J 339 D) (E (J 413 D) D))) (E (J 543 D) (E (J 793 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) (E (J 163 D) D)) D) D) (E (J 267 D) D)) D) (E (J 555 D) D)) (E (J 1445 D) D))) (E (J 39 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk110 : (State.search 4459 5600 29 3).Closed :=
  checkCertificate_sound cert_chunk110 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk111 : Certificate := (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) D) D) D) (E (J 163 D) (E (J 167 D) D))) D) D) (E (J 189 D) (E (J 193 D) D))) D) (E (J 213 D) (E (J 219 D) D))) D) D) (E (J 271 D) (E (J 287 D) D))) (E (J 303 D) (E (J 323 D) D))) D) (E (J 405 D) (E (J 445 D) D))) D) D) (E (J 981 D) (E (J 1323 D) D))) (E (J 2113 D) (E (J 5239 D) D)))) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) D) D) D) D) D) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 177 D) D)) D) (E (J 191 D) D)) D) D) D) (E (J 233 D) D)) D) D) (E (J 285 D) D)) D) (E (J 345 D) D)) D) D) (E (J 535 D) D)) (E (J 673 D) D)) D) (E (J 1525 D) D)) D)) (E (J 63 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk111 : (State.power 4459 5600 23 1 2).Closed :=
  checkCertificate_sound cert_chunk111 _ (by decide +kernel)

end OddValuation17
