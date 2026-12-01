import OddValuation17.Certificate017

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk144 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) (E (J 55 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) D)) D) D) (E (J 93 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 103 D) D)) D) (E (J 139 D) D)) D) D) (E (J 481 D) (E (J 937 D) D)))) (E (J 29 (P (P (P D D) D) (E (J 3799 D) D))) D))) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 121 D) D)) D) D) (E (J 155 D) D)) D) D) (E (J 247 D) D)) D) (E (J 475 D) D)) (E (J 1009 D) D))) (E (J 43 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk144 : (State.search 285719 352944 19 3).Closed :=
  checkCertificate_sound cert_chunk144 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk145 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 65 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) D)) D) (E (J 101 D) D)) (E (J 115 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 111 D) D)) D) D) (E (J 151 D) D)) D) (E (J 213 D) D)) (E (J 279 D) D)) D) (E (J 985 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 115 D) D)) D) D) (E (J 145 D) D)) D) D) (E (J 223 D) D)) D) (E (J 393 D) D)) (E (J 697 D) D)) D)) (E (J 39 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk145 : (State.search 218491 274512 29 3).Closed :=
  checkCertificate_sound cert_chunk145 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk146 : Certificate := (P (P (P (S (State.search 16807 19608 19 4) chunk143) (E (S (State.search 285719 352944 19 3) chunk144) (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 133 D) D)) D)) D) D) (E (J 31 (P (P (P (P D D) (E (J 257 D) D)) D) D)) D)) D) (E (J 45 D) D)) D))) D) (E (J 15 (P (P (P (P (P (P (S (State.search 218491 274512 29 3) chunk145) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) (E (J 141 D) D)) D) (E (J 151 D) D)) D) D) D) (E (J 175 D) D)) D) D) (E (J 203 D) D)) D) (E (J 233 D) D)) D) D) (E (J 305 D) D)) (E (J 345 D) D)) D) (E (J 485 D) D)) D) D) (E (J 1635 D) D)) (E (J 15339 D) D))) (E (J 65 D) D))) D) (E (J 121 D) (E (J 179 D) D))) (E (J 439 D) D))) (E (J 17 (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 43 D) D)) (E (J 49 D) D)) D) D) (E (J 87 D) D)) D) (E (J 375 D) D))) (E (J 17 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk146 : (State.search 16807 19608 13 4).Closed :=
  checkCertificate_sound cert_chunk146 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk147 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 73 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 77 D) D)) D) D) (E (J 85 D) D)) (E (J 91 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D) (E (J 147 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 137 D) D)) (E (J 149 D) D)) D) D) (E (J 205 D) D)) D) D) (E (J 401 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk147 : (State.search 184877 235296 43 3).Closed :=
  checkCertificate_sound cert_chunk147 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk148 : Certificate := (P (P (P (P (P (P (S (State.search 184877 235296 43 3) chunk147) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 131 D) D)) D) D) (E (J 161 D) D)) (E (J 177 D) D)) D) D) (E (J 267 D) D)) D) D) (E (J 725 D) D)) D)) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 137 D) D)) D) D) (E (J 159 D) D)) (E (J 169 D) D)) D) (E (J 197 D) D)) D) D) (E (J 277 D) D)) (E (J 327 D) D)) D) D) (E (J 855 D) D)) D)) D)) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 203 D) D)) D) (E (J 221 D) D)) D) D) D) (E (J 277 D) D)) D) D) (E (J 357 D) D)) D) (E (J 453 D) D)) D) D) (E (J 851 D) D)) (E (J 1259 D) D)) D)) (E (J 71 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk148 : (State.search 184877 235296 31 3).Closed :=
  checkCertificate_sound cert_chunk148 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk149 : Certificate := (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 39 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 41 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 77 D) D)) D) D) (E (J 125 D) D)) (E (J 173 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) (E (J 55 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) D)) D) D) (E (J 93 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 103 D) D)) D) (E (J 139 D) D)) D) D) (E (J 483 D) D))) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P D D) D) (E (J 157 D) D)) D) D) (E (J 247 D) D)) D) (E (J 477 D) D)) (E (J 1017 D) D))) D)) (E (P D (E (J 45 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk149 : (State.search 117649 137257 17 4).Closed :=
  checkCertificate_sound cert_chunk149 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk150 : Certificate := (P (P (P (S (State.search 117649 137257 17 4) chunk149) D) (E (J 15 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 65 D) D)) D) D)) (E (P (P (P D (E (J 69 D) D)) D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 85 D) D)) D) (E (J 101 D) D)) (E (J 115 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) D) (E (J 151 D) D)) D) (E (J 213 D) D)) (E (J 279 D) D)) D) (E (J 991 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P D (E (J 145 D) D)) D) D) (E (J 223 D) D)) D) (E (J 395 D) D)) (E (J 701 D) D)) D)) D)) D) D) (E (J 57 (P D (E (J 17267 D) D))) D)) D) (E (J 121 D) (E (J 181 D) D))) (E (J 439 D) D))) (E (J 17 (P (P D D) (E (J 375 D) D))) D))) (E (J 19 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 403 D) D)) D) D)) (E (J 43 (P (P (P (P D D) D) (E (J 729 D) D)) D)) D)) D) (E (J 49 (P (P D (E (J 861 D) D)) D)) D)) D) D) (E (J 67 D) D)) (E (J 77 D) D)) D) D) (E (J 251 D) D)) D)) (E (J 25 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk150 : (State.search 117649 137257 11 4).Closed :=
  checkCertificate_sound cert_chunk150 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk151 : Certificate := (E (P (P (S (State.search 16807 19608 13 4) chunk146) (E (J 19 (P (P (P (P (P (S (State.search 184877 235296 31 3) chunk148) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 285 D) D)) (E (J 301 D) D)) D) (E (J 337 D) D)) (E (J 359 D) D)) D) (E (J 421 D) D)) D) D) D) (E (J 687 D) D)) D) D) (E (J 1537 D) D)) D) (E (J 20751 D) D))) (E (J 85 D) D))) D) D) (E (J 251 D) (E (J 461 D) D))) D)) (E (J 25 (P (P (P (P (P (P (P (P D (E (J 65 D) D)) D) (E (J 79 D) D)) D) D) (E (J 137 D) D)) (E (J 195 D) D)) D)) (E (J 25 D) D)))) D) (E (P (S (State.search 117649 137257 11 4) chunk150) D) (E (P (P (P (P (P (P (P D D) (E (P (P D (E (P D D) D)) D) D)) (E (P (P (P D (E (J 29 D) D)) D) (E (J 39 D) D)) D)) D) (E (J 15 (P (P (P (P (P D D) (E (J 57 D) D)) D) (E (J 121 D) D)) (E (J 439 D) D))) D)) (E (J 19 (P (P (P (P D D) D) (E (J 251 D) D)) D)) (E (J 25 D) D))) D) (E (P (P (P D (E (J 15 D) D)) (E (J 19 D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk151 : (State.power 1 1 7 5 4).Closed :=
  checkCertificate_sound cert_chunk151 _ (by decide +kernel)

end OddValuation17
