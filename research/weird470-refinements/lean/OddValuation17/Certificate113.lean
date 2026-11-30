import OddValuation17.Certificate112

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk904 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (J 103 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) D) (E (J 129 D) D)) D) D) (E (J 151 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 147 D) D)) D) D) (E (J 167 D) D)) D) (E (J 185 D) D)) D) D) (E (J 229 D) D)) (E (J 251 D) D)) D) (E (J 317 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk904 : (State.search 134113 172800 61 3).Closed :=
  checkCertificate_sound cert_chunk904 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk905 : Certificate := (P (P (P (P (P (P (P (S (State.search 134113 172800 61 3) chunk904) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) (E (J 261 D) D)) (E (J 291 D) D)) D) (E (J 383 D) D)) D) D) (E (J 859 D) D)) D)) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 175 D) D)) D) (E (J 189 D) D)) D) D) D) (E (J 229 D) D)) D) D) (E (J 281 D) D)) D) (E (J 337 D) D)) D) D) (E (J 517 D) D)) (E (J 645 D) D)) D) (E (J 1383 D) D)) D)) D)) D) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 285 D) D)) (E (J 301 D) D)) D) (E (J 341 D) D)) D) D) D) (E (J 499 D) D)) D) D) (E (J 833 D) D)) D) (E (J 1673 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk905 : (State.search 134113 172800 47 3).Closed :=
  checkCertificate_sound cert_chunk905 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk906 : Certificate := (P (P (P (P (S (State.search 5831 7200 31 4) chunk901) (E (P (P (P (S (State.search 169099 216000 37 3) chunk903) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 497 D) D)) (E (J 543 D) D)) D) (E (J 677 D) D)) (E (J 777 D) D)) D) (E (J 1133 D) D)) D) D) D)) (E (J 97 D) D))) (E (P D (E (J 99 D) D)) D))) D) D) (E (J 27 (P (P (P (P (P (P (P (P (P (S (State.search 134113 172800 47 3) chunk905) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P D (E (J 515 D) D)) D) (E (J 633 D) D)) (E (J 719 D) D)) D) (E (J 1015 D) D)) D) D) D) (E (J 14895 D) D))) D)) (E (J 97 (P (P (P (P (P (P D (E (J 999 D) D)) (E (J 1205 D) D)) D) (E (J 2125 D) D)) (E (J 3569 D) D)) D)) D)) D) (E (J 131 D) D)) D) D) (E (J 401 D) (E (J 677 D) D))) (E (J 3043 D) D))) (E (J 29 (P (P (P (P D (E (J 173 D) D)) D) D) (E (J 1489 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk906 : (State.search 5831 7200 23 4).Closed :=
  checkCertificate_sound cert_chunk906 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk907 : Certificate := (E (P (P (S (State.search 5831 7200 23 4) chunk906) D) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 425 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 573 D) D)) D) D) (E (J 1061 D) D)) D) D)) D) D) (E (J 83 (P (P (P (P (P (P (P D (E (J 611 D) D)) D) D) D) (E (J 1393 D) D)) D) D)) D)) (E (J 85 (P (P (P (P (P (P D (E (J 797 D) D)) D) D) D) (E (J 2969 D) D)) D)) D)) D) (E (J 93 (P (P (P D D) (E (J 2355 D) D)) D)) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D) (E (J 145 D) D)) D) D) (E (J 223 D) D)) D) (E (J 397 D) D)) (E (J 713 D) D)) D)) (E (J 43 D) D))) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 65 D) D)) D) D) D)) (E (P (P (P (P D (E (J 75 D) D)) D) D) (E (J 125 D) D)) D)) D) D) (E (J 31 (P (P (P (P D D) (E (J 231 D) D)) D) D)) D)) D) (E (J 43 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk907 : (State.power 343 400 17 1 4).Closed :=
  checkCertificate_sound cert_chunk907 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk908 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 175 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) (E (J 153 D) D)) (E (J 163 D) D)) D) (E (J 189 D) D)) D) D) (E (J 261 D) D)) (E (J 303 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk908 : (State.search 209573 268800 53 3).Closed :=
  checkCertificate_sound cert_chunk908 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk909 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P D (E D D)) D)) D) (E (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 123 D) D)) D)) D) D) D)) D) D) (E (P (P (S (State.search 209573 268800 53 3) chunk908) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk909 : (State.search 4459 5600 47 4).Closed :=
  checkCertificate_sound cert_chunk909 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk910 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 93 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) (E (J 123 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 151 D) D)) D) (E (J 173 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) (E (J 155 D) D)) (E (J 165 D) D)) D) (E (J 191 D) D)) D) D) (E (J 263 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) D) D) (E (J 161 D) D)) D) (E (J 179 D) D)) D) D) (E (J 219 D) D)) (E (J 239 D) D)) D) (E (J 299 D) D)) D) D) (E (J 527 D) D)) (E (J 739 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk910 : (State.search 191737 246400 53 3).Closed :=
  checkCertificate_sound cert_chunk910 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk911 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 105 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 137 D) D)) (E (J 143 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 169 D) D)) (E (J 181 D) D)) D) (E (J 213 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 157 D) D)) D) D) (E (J 187 D) D)) (E (J 201 D) D)) D) (E (J 243 D) D)) D) D) (E (J 373 D) D)) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) D) (E (J 197 D) D)) D) (E (J 223 D) D)) D) D) (E (J 289 D) D)) (E (J 325 D) D)) D) (E (J 447 D) D)) D) D) (E (J 1265 D) D)) (E (J 4111 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk911 : (State.search 182819 235200 53 3).Closed :=
  checkCertificate_sound cert_chunk911 _ (by decide +kernel)

end OddValuation17
