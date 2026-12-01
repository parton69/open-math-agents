import OddValuation17.Certificate094

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk760 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 1309 1728 157 3) chunk759) D) D) (E (J 295 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 2397 D) D)) D) D) (E (J 2749 D) D)) D) D) D) D) D) D) (E (J 4335 D) D)) D) (E (J 5251 D) D)) (E (J 5885 D) D)) D) (E (J 7801 D) D)) D) D) D) D) D)) D)) (E (J 303 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 3039 D) D)) D) D) (E (J 3631 D) D)) D) D) D) D) D) D) (E (J 7027 D) D)) D) (E (J 9793 D) D)) (E (J 12249 D) D)) D) (E (J 25079 D) D)) D)) D)) D) D) D) D) (E (J 355 D) D)) (E (J 367 D) D)) D) D) (E (J 419 D) D)) D) (E (J 467 D) D)) D) D) D) D) D) D) (E (J 853 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk760 : (State.search 1309 1728 113 3).Closed :=
  checkCertificate_sound cert_chunk760 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk761 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P D (E (P (P D (E D D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P D (E (J 75 D) D)) D)) D) (E (P (P (P (P D D) (E (J 79 D) D)) (E (J 83 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 127 D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk761 : (State.search 847 1064 53 4).Closed :=
  checkCertificate_sound cert_chunk761 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk762 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 81 D) D)) D) D) D)) (E (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 121 D) D)) D) (E (J 133 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 101 (P D (E D D))) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 145 D) D)) D) D) (E (J 183 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk762 : (State.search 39809 51072 59 3).Closed :=
  checkCertificate_sound cert_chunk762 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk763 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 119 D) D)) D) (E (J 129 D) D)) D) D) (E (J 147 D) D)) (E (J 157 D) D)) D) (E (J 181 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 139 D) D)) D) D) (E (J 161 D) D)) (E (J 171 D) D)) D) (E (J 201 D) D)) D) D) (E (J 283 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk763 : (State.search 36421 46816 59 3).Closed :=
  checkCertificate_sound cert_chunk763 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk764 : Certificate := (P (P (P (P (P (P (S (State.search 36421 46816 59 3) chunk763) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 131 D) D)) D) D) D) (E (J 147 D) D)) D) D) (E (J 169 D) D)) D) (E (J 187 D) D)) D) D) (E (J 231 D) D)) (E (J 255 D) D)) D) (E (J 323 D) D)) D) D) (E (J 605 D) D)) (E (J 905 D) D)) D)) D)) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 147 D) D)) D) (E (J 155 D) D)) (E (J 159 D) D)) D) (E (J 169 D) D)) (E (J 175 D) D)) D) (E (J 189 D) D)) D) D) D) (E (J 229 D) D)) D) D) (E (J 279 D) D)) D) (E (J 337 D) D)) D) D) (E (J 515 D) D)) (E (J 639 D) D)) D) (E (J 1361 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk764 : (State.search 36421 46816 47 3).Closed :=
  checkCertificate_sound cert_chunk764 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk765 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P D D) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 111 D) D)) D) D) (E (J 127 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 107 D) D)) D) (E (J 111 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 137 D) D)) D) (E (J 149 D) D)) D) D) (E (J 177 D) D)) (E (J 191 D) D)) D) (E (J 225 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk765 : (State.search 34727 44688 61 3).Closed :=
  checkCertificate_sound cert_chunk765 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk766 : Certificate := (P (P (P (P (S (State.search 34727 44688 61 3) chunk765) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 163 D) D)) D) D) (E (J 197 D) D)) (E (J 213 D) D)) D) (E (J 257 D) D)) D) D) (E (J 411 D) D)) D)) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 125 D) D)) D) (E (J 129 D) D)) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 153 D) D)) D) D) D) (E (J 177 D) D)) D) D) (E (J 207 D) D)) D) (E (J 237 D) D)) D) D) (E (J 313 D) D)) (E (J 355 D) D)) D) (E (J 503 D) D)) D) D) (E (J 1845 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk766 : (State.search 34727 44688 53 3).Closed :=
  checkCertificate_sound cert_chunk766 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk767 : Certificate := (P (P (P (P (P (S (State.search 34727 44688 53 3) chunk766) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) D) D) D) D) D) D) (E (J 177 D) D)) D) (E (J 187 D) D)) (E (J 195 D) D)) D) (E (J 209 D) D)) (E (J 217 D) D)) D) (E (J 239 D) D)) D) D) D) (E (J 305 D) D)) D) D) (E (J 405 D) D)) D) (E (J 537 D) D)) D) D) (E (J 1197 D) D)) (E (J 2197 D) D)) D)) D)) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 161 D) D)) D) D) (E (J 169 D) D)) (E (J 171 D) D)) D) D) D) D) (E (J 187 D) D)) (E (J 191 D) D)) D) D) (E (J 203 D) D)) D) (E (J 215 D) D)) D) D) D) D) D) D) (E (J 271 D) D)) D) (E (J 297 D) D)) (E (J 311 D) D)) D) (E (J 351 D) D)) (E (J 377 D) D)) D) (E (J 445 D) D)) D) D) D) (E (J 751 D) D)) D) D) (E (J 1891 D) D)) D)) (E (J 81 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk767 : (State.search 34727 44688 43 3).Closed :=
  checkCertificate_sound cert_chunk767 _ (by decide +kernel)

end OddValuation17
